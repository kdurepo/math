# P vs NP 작업 상태표

마지막 점검: 2026-12-12. 전체 커밋 268개와 Actions 실행 450개를 최신순으로 검토한 결과입니다.
P vs NP는 열린 문제이며, 이 저장소의 어떤 정리도 그것을 해결하지 않습니다.

## 1. 알려진 사실 (커널 검증)

| 내용 | 위치 | CI |
|---|---|---|
| P ⊆ NP | `p-subset-np.yml` | ✅ |
| R3.H1: P ⊆ P/poly (다른 기여자의 증명을 고정해 검증) | `r3-h1-verify.yml` | ✅ |

## 2. 동치 재진술 (목표를 바꿔 말한 것, 줄인 것은 아님)

- `BB1.hypothesis_iff : Hypothesis ↔ P = NP` (`proofs/BB1Hypothesis.lean`)
- `np_subset_p_iff_verifier_deciders`, `disproof_from_exact_polytime_count` 등 (`proofs/ComplexityTheory.P_ne_NP.lean`)

## 3. 국소 보조정리 (참이지만 P vs NP와 거리가 있음)

- 게이트별 역연산, 회로 SAT ↔ 표 SAT 동치 (`checks/GateSAT_Generalized.lean`)
- 대수 보조정리 (`checks/AlgebraicSATLeftToSolve.lean`, `checks/PvsNPAlgebraTheory.lean`)

## 4. 장벽 결과 (저장소가 스스로 증명한 음의 결과)

- 정확한 좌표 사영의 지수 CNF 표현 하한 (커밋 2c2df60)
- 고정 순서 잔여 상태 지수 장벽 (7fd7251), 명시적 지수 장애물 가족 (e5d6ca6)
- 제한 없는 감소 보조정리가 거짓임 (6e1c357)

## 5. 거짓이거나 내용이 없는 것

| 정리 | 문제 | 처리 |
|---|---|---|
| `SATPolyBound.poly_state_bound` 외 3개 | 거짓 (m = 0에서 512 ≤ 0 등) | `checks/SATPolyBound.lean`에서 부정을 증명 |
| `AlgebraicSAT.state_bound_poly`, `SAT_poly_time` | 위 거짓 정리에 의존 | 제거 |
| `satCorrectnessAndProjectedBound` (research/ksat-2sat 브랜치) | `steps`를 존재 양화로 고를 수 있어 공허함. 같은 파일의 `arbitraryBudgetWitness`가 steps = 0으로 보여 줌 | 그 브랜치에 표시 필요 |
| `time_bound`, `space_bound` 류 | 비용 함수가 실행과 무관한 공식 | 의미 없음으로 분류 |

비용 정리 규칙: `steps`는 실행 가능한 해석기(연료 지정 인터프리터 또는 Mathlib TM2)의 실제 단계 수로 **정의**되어야 하며, 존재 양화로 고를 수 있으면 안 됩니다.

## 6. 열린 의무

- P = NP 방향: `NP ⊆ P`. OMA disproof 게이트가 계속 빨간불인 이유이며, 마지막 로그의 남은 목표가 정확히 이것입니다.
- P ≠ NP 방향 (R3 경로): H2(강도 증폭 정리의 정확한 형식화, 알려진 수학)와 H3(Gap-MCSP 회로 하한, 열린 문제).

## 7. CI 범위

- `research/*.lean`과 `checks/SATPolyBound.lean`은 `lean-research.yml`이 컴파일합니다 (2026-12-12 추가). 그 전에는 어떤 작업도 이 파일들을 컴파일하지 않았습니다.
- `SAT correctness`(test.yml)는 파이썬 테스트일 뿐입니다.
