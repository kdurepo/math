
import numpy as np
import pandas as pd
import yfinance as yf
import matplotlib.pyplot as plt

# ==========================================
# 1. 설정
# ==========================================

TICKER = "NVDA"
PERIOD = "max"
INTERVAL = "1d"

DEPTH = 8
K = 2**DEPTH

# ==========================================
# 2. 실제 주가 데이터 다운로드
# ==========================================

df = yf.download(
    TICKER,
    period=PERIOD,
    interval=INTERVAL,
    auto_adjust=True,
    multi_level_index=False,
    progress=False
)

if df.empty:
    raise RuntimeError("주가 다운로드 실패")

close = df["Close"].squeeze().dropna()

price = close.to_numpy(dtype=float)
dates = close.index

if len(price) < 20 or np.any(price <= 0):
    raise RuntimeError("유효한 주가 데이터 부족")

# 데이터 개수 자동 결정
N = min(4096, (len(price)-1)//2)

returns = np.diff(np.log(price))

# ==========================================
# 3. BUSY-WAVE 전체 위상 동기화
# ==========================================

def wave_cycle(r):

    n = len(r)

    mu = r.mean()
    sigma = max(r.std(), 1e-12)

    # 비선형 변환
    wave = np.arcsinh((r-mu)/sigma)

    # 전체 사인파 분해
    spectrum = np.fft.rfft(wave)

    # 위상 동기화 및 한 주기 생성
    cycle = np.fft.irfft(spectrum, n=n)

    # 원래 스케일 복원
    return mu + sigma*np.sinh(cycle)

# ==========================================
# 4. 방향점 생성 및 전체 연결
# ==========================================

u = np.linspace(0, 1, K+1)

weights = np.diff(
    (1-np.cos(np.pi*u))/2
)

def connect(start_price, cycle):

    # 방향열
    D = np.sign(cycle)

    # 방향점 대량 생성
    direction_points = np.repeat(D, K)

    # 미세 이동량
    movement = (
        D[:, None]
        * np.abs(cycle[:, None])
        * weights
    ).ravel()

    # 모든 방향점 연결 및 주가 복원
    line = start_price * np.exp(
        np.r_[0, np.cumsum(movement)]
    )

    return line, direction_points

# ==========================================
# 5. 실제 워크포워드 백테스팅
# ==========================================

backtest = np.full(len(price), np.nan)

# 과거 각 시점에서 당시 데이터만 사용
for t in range(N, len(price)-1):

    past_returns = returns[t-N:t]

    # 방향열 계산
    cycle = wave_cycle(past_returns)

    # 다음 한 시점 예측
    line, _ = connect(
        price[t],
        cycle[:1]
    )

    backtest[t+1] = line[-1]

# ==========================================
# 6. 현재 시점 미래 한 주기 예측
# ==========================================

cycle = wave_cycle(returns[-N:])

future, directions = connect(
    price[-1],
    cycle
)

now = len(price)-1

future_t = now + np.arange(
    len(future)
)/K

# ==========================================
# 7. 방향 종료점 추출
# ==========================================

ends = np.flatnonzero(
    directions[1:] != directions[:-1]
) + 1

up_end = ends[directions[ends-1] > 0]
down_end = ends[directions[ends-1] < 0]

# ==========================================
# 8. 결과 출력
# ==========================================

agreement = np.mean(
    np.sign(np.diff(future)) == directions
)*100

print("="*45)
print("BUSY-WAVE REAL STOCK")
print("="*45)

print("종목:", TICKER)
print("전체 데이터:", len(price))
print("사용 주기:", N)
print("마지막 거래일:", dates[-1])
print("현재 가격:", price[-1])

print("생성 방향점:", len(directions))
print("방향 연결 보존율:", agreement, "%")

print("상승 종료점:", len(up_end))
print("하락 종료점:", len(down_end))

print("다음 예측 가격:", future[K])

print(
    "다음 방향:",
    "상승" if directions[0] > 0
    else "하락" if directions[0] < 0
    else "유지"
)

if len(ends) > 0:
    print(
        "첫 방향 종료까지:",
        ends[0]/K,
        "거래일"
    )

# ==========================================
# 9. CSV 저장
# ==========================================

pd.DataFrame({
    "Date": dates,
    "Actual": price,
    "Backtest": backtest
}).to_csv(
    "backtest.csv",
    index=False
)

pd.DataFrame({
    "Future_Session": future_t-now,
    "Prediction": future
}).to_csv(
    "future.csv",
    index=False
)

pd.DataFrame({
    "Future_Session": future_t[ends]-now,
    "Price": future[ends],
    "Ending_Direction": directions[ends-1]
}).to_csv(
    "turning_points.csv",
    index=False
)

# ==========================================
# 10. 하나의 그래프
# ==========================================

plt.figure(figsize=(18, 8))

# 실제 주가
plt.plot(
    np.arange(len(price)),
    price,
    color="black",
    linewidth=1.5,
    label="Actual Price"
)

# 워크포워드 백테스트
plt.plot(
    backtest,
    color="red",
    linewidth=1,
    alpha=0.85,
    label="Backtest"
)

# 현재 시점 미래선
plt.plot(
    future_t,
    future,
    color="blue",
    linewidth=1.2,
    label="Future Prediction"
)

# 상승 종료점
plt.scatter(
    future_t[up_end],
    future[up_end],
    color="blue",
    s=5
)

# 하락 종료점
plt.scatter(
    future_t[down_end],
    future[down_end],
    color="red",
    s=5
)

# 현재 시점
plt.axvline(
    now,
    color="blue",
    linestyle="--",
    alpha=0.5
)

plt.axvline(
    N,
    color="red",
    linestyle="--",
    alpha=0.5
)

# 실제 날짜를 시간축에 표시
ticks = np.linspace(
    0, now, 8, dtype=int
)

plt.xticks(
    np.r_[ticks, now+N],
    [dates[i].strftime("%Y-%m-%d")
     for i in ticks]
    + [f"+{N} sessions"],
    rotation=20
)

plt.title(
    f"BUSY-WAVE | {TICKER}"
)

plt.xlabel("Trading Sessions")
plt.ylabel("Adjusted Stock Price")
plt.legend()
plt.grid(alpha=0.2)
plt.tight_layout()
plt.show()
