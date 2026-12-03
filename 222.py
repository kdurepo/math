import numpy as np
import matplotlib.pyplot as plt

# 1. 비선형 문제 데이터
N = 50

t_past = np.linspace(0, 2*np.pi, N)
t_future = np.linspace(2*np.pi, 4*np.pi, N)

y_past = np.sinh(2*np.sin(1.3*t_past + 0.4))

# 2. 정확한 미분 (수치 미분 사용 X)
dy_past = (
    2.6
    * np.cosh(2*np.sin(1.3*t_past + 0.4))
    * np.cos(1.3*t_past + 0.4)
)

# 3. 비선형 스케일 제거
z = np.arcsinh(y_past) / 2

# 연쇄법칙으로 정확한 미분 변환
dz = dy_past / (2*np.sqrt(1+y_past**2))

# 4. 주파수 불변식으로 주파수 추출
mask = 1-z**2 > 1e-8

omega = np.sqrt(
    np.sum(dz[mask]**2)
    / np.sum(1-z[mask]**2)
)

# 5. 비선형 파동을 직선으로 펼치기
phase = np.unwrap(
    np.arctan2(z, dz/omega)
)

# 6. 선형 외삽
a, b = np.polyfit(t_past, phase, 1)

phase_future = a*t_future + b

# 7. 원래 비선형 스케일 복원
predicted = np.sinh(
    2*np.sin(phase_future)
)

# 8. 미래 정답 (검증에만 사용)
actual = np.sinh(
    2*np.sin(1.3*t_future + 0.4)
)

# 9. 결과 확인
print("추출 주파수:", omega)
print("선형 기울기:", a)
print("선형 절편:", b)

print("최대 예측 오차:",
      np.max(np.abs(actual-predicted)))

print("RMSE:",
      np.sqrt(np.mean((actual-predicted)**2)))

print("방향 일치율:",
      np.mean(
          np.sign(np.diff(actual))
          == np.sign(np.diff(predicted))
      )*100)

# 10. 시각화
fig, ax = plt.subplots(3, 1, figsize=(12, 10))

ax[0].plot(t_past, y_past, color="black")
ax[0].set_title("Nonlinear Input")

ax[1].plot(t_past, phase, color="black")
ax[1].plot(t_future, phase_future, color="blue")
ax[1].set_title("Linear Phase Prediction")

ax[2].plot(t_past, y_past,
           color="black", label="Past")

ax[2].plot(t_future, actual,
           color="red", label="Actual")

ax[2].plot(t_future, predicted,
           color="blue", linestyle="--",
           label="Prediction")

ax[2].legend()
ax[2].set_title("Restored Nonlinear Prediction")

plt.tight_layout()
plt.show()
