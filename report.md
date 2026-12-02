# Unified Hybrid SAT Solver 자동 벤치마크 및 복잡도 보고서

## 1. 생성된 산출물
- `bigO.pdf`: 입력 크기($n$)별 실행 시간 및 메모리 회귀 그래프
- `bigO_data.json`: 원시 프로파일링 측정 데이터
- `report.md`: 사례별 실행 결과, 모드 전환, 모델 검증 및 경험적 시간·공간 복잡도 요약

## 2. 함수별 경험적 시간·공간 복잡도 추론
| 벤치마크 함수 | 추론 시간 복잡도 | 추론 공간 복잡도 |
| :--- | :---: | :---: |
| `track_case1_algebraic_compress` | `O(n**2)` | `O(n**1.90)` |
| `track_case2_independent_split` | `O(n**2)` | `O(n)` |
| `track_case5_chain_exact` | `O(n**2.36)` | `O(n**1.10)` |
| `track_case3_half_core_switch` | `O(n**2.55)` | `O(n)` |
| `track_case4_worst_expander_core` | `O(n**6.30)` | `O(n)` |
| `track_case6_random_3sat` | `O(n**3)` | `O(n*log(n))` |

## 3. 대표 구간 실행 및 모델 검증 상세
| 케이스 | 변수 수(n) | 판정 | 실행 모드 | 연산 이벤트 | 탐색 노드 | 소요 시간(ms) | 모델 검증 |
| :--- | :---: | :---: | :--- | :---: | :---: | :---: | :---: |
| case1_algebraic_compress | 16 | SAT | SAT_BY_REDUCE | 224 | 0 | 2.608 | PASS |
| case2_independent_split | 16 | SAT | SAT_BY_REDUCE | 1936 | 0 | 0.689 | PASS |
| case5_chain_exact | 16 | SAT | SAT_BY_REDUCE | 559 | 0 | 0.140 | PASS |
| case1_algebraic_compress | 80 | SAT | SAT_BY_REDUCE | 3680 | 0 | 5.251 | PASS |
| case2_independent_split | 80 | SAT | SAT_BY_REDUCE | 44240 | 0 | 7.683 | PASS |
| case5_chain_exact | 80 | SAT | SAT_BY_REDUCE | 13039 | 0 | 1.714 | PASS |
| case1_algebraic_compress | 152 | SAT | SAT_BY_REDUCE | 12464 | 0 | 16.150 | PASS |
| case2_independent_split | 152 | SAT | SAT_BY_REDUCE | 157928 | 0 | 26.750 | PASS |
| case5_chain_exact | 152 | SAT | SAT_BY_REDUCE | 46663 | 0 | 6.583 | PASS |
| case3_half_core_switch | 16 | SAT | EXACT_SEPARATOR_SOLVE | 1983 | 2 | 0.796 | HYBRID_BOUND |
| case4_worst_expander_core | 16 | SAT | HYBRID_SUBEXP_KERNEL | 5669 | 0 | 0.899 | HYBRID_BOUND |
| case6_random_3sat | 16 | SAT | HYBRID_SUBEXP_KERNEL | 6581 | 0 | 1.347 | HYBRID_BOUND |
| case3_half_core_switch | 58 | SAT | HYBRID_SUBEXP_KERNEL | 10828 | 0 | 1.618 | HYBRID_BOUND |
| case4_worst_expander_core | 58 | SAT | HYBRID_SUBEXP_KERNEL | 93830 | 0 | 14.935 | HYBRID_BOUND |
| case6_random_3sat | 58 | SAT | HYBRID_SUBEXP_KERNEL | 44370 | 0 | 6.738 | HYBRID_BOUND |
| case3_half_core_switch | 106 | SAT | HYBRID_SUBEXP_KERNEL | 41314 | 0 | 6.209 | HYBRID_BOUND |
| case4_worst_expander_core | 106 | SAT | HYBRID_SUBEXP_KERNEL | 1604258 | 0 | 397.216 | HYBRID_BOUND |
| case6_random_3sat | 106 | SAT | HYBRID_SUBEXP_KERNEL | 429942 | 0 | 94.336 | HYBRID_BOUND |
