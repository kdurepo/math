# OMA supplementary result · Switch projection

[Lean file](OMA.SwitchProjection.lean) · Related problem `ComplexityTheory.P_ne_NP` · Lean 4.33.1 with Mathlib

## 일반화한 규칙

변수 전체를 V, 제거할 변수 집합을 G, 그 안에서 먼저 값을 정하는 변수를 S라고 한다. p는 S에 적용할 배정이다. 변수 선택에 쓰던 등장 횟수와 중앙값은 후보를 고르는 방법이다. 정리는 선택 방법과 무관하다.

1. G에 닿지 않는 절은 남긴다.
2. G에 닿는 절 중 p가 이미 참으로 만든 절은 제외한다.
3. 나머지 각 절에서 G 안에 있고 S 밖에 있는 리터럴만 유지한다. 빈 절도 보존한다.
4. 이 식에 해 q가 있으면 p와 q를 결합한다. 이때만 G에 닿는 모든 절을 지울 수 있다. 각 절에 최대 두 리터럴이 남으면 기존 2-SAT 알고리즘을 쓸 수 있다.

**sound**는 원본과 잔여식의 만족 가능성이 같음을 증명한다. 투영식이 거짓이면 해당 후보를 기각한다. 원본의 UNSAT을 선언할 근거는 없다.

## 일반화의 한계

**noProperProjection**은 변수 세 개 이상의 모든 크기에 대해 만족 가능한 반례를 구성한다. 모든 서로 다른 세 변수에 긍정과 부정이 섞인 여섯 절을 둔다. 전부 참 또는 전부 거짓이면 만족한다.

G 안의 i와 밖의 j를 고른 후 제3의 변수 k를 고른다. i와 k의 리터럴을 주어진 배정에서 거짓으로 만들고 j의 부호를 i와 반대로 고른다. 이 절은 반드시 원본에 있고 G의 값만으로는 참이 되지 않는다. 어떤 비어 있지 않은 진부분집합도 이 규칙으로 지울 수 없다. 전체 집합을 택하거나 다른 동치 변환을 쓰는 경우는 배제하지 않는다.

**residualBudget**은 잔여 변수 수 r이 log₂((n+2)^d) 이하일 때 후보 배정 수가 (n+2)^d 이하임을 증명한다. 모든 입력에서 그 조건이 성립한다는 결론은 없다.

## Verification

Run `lake env lean submission/OMA.SwitchProjection.lean` from a Mathlib project. This self-contained research lemma file is scoped to OMA.SwitchProjection. It is not a proof of OMA.solution or OMA.disproof. The Python implementation itself was not formally verified.
