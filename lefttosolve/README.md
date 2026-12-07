# lefttosolve — kdurepo/math `research/p-vs-np` 단일 검증 게이트

이 폴더는 브랜치에 28개까지 흩어져 있던 GitHub Actions 워크플로우를 **하나의 Lean 4 검증
워크플로우**(`.github/workflows/lefttosolve-lean-verify.yml`)로 합치면서, 그 게이트가 실제로
무엇을 검사하는지를 담아 둔 곳이다.

## 구조

| 경로 | 역할 |
| --- | --- |
| `sources.txt` | 하나의 산출물로 이어붙일 `research/` 모듈 목록(순서 고정) |
| `proofs/PvsNP.lean` | 그 산출물의 마지막 조각 — 공식 목표에 대해 **증명된 조건부 정리만** 진술 |
| `support/StrongReductionAuto.lean` | 순수 Lean 4 코어: 강축약 + 단위전파 사슬 가족의 무조건 다항 상계 |
| `support/HotSATReduction.lean` | 순수 Lean 4 코어: HoTT `Path`/`Equiv` 기반 축약 동치와 사슬 가족 증인 |
| `tools/lint.py` | 정적 게이트(업스트림 `lefttosolve2/open-math-agents` `tools/lint.py` 규칙) |
| `tools/check.sh` | 조립 → 정적 게이트 → 컴파일 → 공리 감사. CI와 로컬이 같은 코드를 쓴다 |
| `support/Erdos64Probe.lean` | 에르되시 64번(에르되시–걔르파시: 최소차수 3이면 2^k 길이 사이클) 유한 탐색 프로브. n=5·6 전 그래프와 페테르센 그래프의 4·8-사이클을 커널 계산(`decide`)으로 확인 |

## 무엇을 검사하나

1. **정적 게이트** — Lean이 실제로 읽는 텍스트(주석 제거, `#print`/`#eval` 진단줄 제거)에
   대해 업스트림 금지 규칙 전부를 적용한다: `sorry`, `admit`, `axiom`, `native_decide`,
   `unsafe`, `partial`, `opaque`, `macro`/`syntax`/`elab`, `initialize`, `run_tac`/`run_elab`/
   `run_meta`, `simproc`, `attribute`(`@[simp]`, `@[local simp]` 제외), 임의 `set_option`,
   문자열 리터럴, 첫 import 이후의 Mathlib 외 import, 그리고 `#eval`/`#print`류 명령.
   컴파일 시점에 코드를 실행하거나 판정 줄을 위조할 수 있는 수단을 전부 막는 것이 목적이다.
2. **컴파일** — `formal-conjectures` `9097e2f90e66d2f6244209cb1c07f7120d17ec53` 핀에서
   `import FormalConjectures.Millennium.PvsNP`로 시작하는 단일 산출물을 `lake env lean`으로 컴파일.
3. **공리 감사** — 아래 선언 전부에 대해 `#print axioms` 결과가
   `[propext, Classical.choice, Quot.sound]` 부분집합이고 `sorryAx`가 0건이어야 통과한다.
   Lean이 낸 `error`가 하나라도 있으면 실패한다.

감사 대상(메인 산출물):

```
IntegratedResearch.conditional_disproof_projected_certificate
IntegratedResearch.conditional_disproof_positive_conditions
IntegratedResearch.conditional_disproof_summary
IntegratedResearch.official_target_iff_certificate
IntegratedResearch.positive_conditions_iff_certificate
StructuralPNP.PNP_FROM_PROJECTED_CERTIFICATE
StructuralPNP.forbidden_overlap_recurrence
StructuralPNP.forbidden_intersection_exact
StructuralPNP.forbidden_union_exact
StructuralPNP.forbidden_vertex_exact
StructuralPNP.existence_iff_noncoverage
```

## 정직한 경계 — 이 게이트가 주장하지 않는 것

* **P ≠ NP를 증명하지 않는다.** `proofs/PvsNP.lean`은 목표 `type_of% @ComplexityTheory.P_ne_NP`를
  오직 조건부 형태로만 진술한다.

  ```lean
  theorem conditional_disproof_projected_certificate :
      ProjectedUniformCertificate → ¬ (type_of% @ComplexityTheory.P_ne_NP)
  theorem conditional_disproof_positive_conditions :
      (PositiveA ∧ PositiveB ∧ PositiveC) → ¬ (type_of% @ComplexityTheory.P_ne_NP)
  ```

  `ProjectedUniformCertificate`(그리고 세 긍정 조건)는 **증명되지 않았다**. 이 정리들은 그 전제가
  성립할 때 무엇이 따라오는지만 말한다.
* 업스트림 `tools/lint.py`가 요구하는 무조건 형태
  `theorem OMA.disproof : ¬ (type_of% @ComplexityTheory.P_ne_NP) := ...`는 **없다**. 이 핀에서
  그 형태는 `sorry`나 커스텀 `axiom`으로만 닫히고, 둘 다 게이트가 거부한다. 그래서 이 게이트는
  조건부 형태를 요구하고 무조건 형태는 **금지**한다(위조 방지). 이것이 업스트림 규칙과 다른
  유일한 지점이며, `tools/lint.py`가 그 이유를 주석으로 밝힌다.
* 강축약 지원 파일 두 개는 "구조적으로 쉬운 입력 가족 위의 증서"다. P = NP가 아니다
  (`PEqualsNPWitness`의 `classOf` 밖에서는 아무것도 주장하지 않는다).
* `research/` 모듈 자체는 손대지 않았고(진단 probe 블록 제거 제외), 게이트는 **산출물**만 검사한다.

## 로컬에서 그대로 돌리기

```bash
FC_DIR=~/formal-conjectures bash lefttosolve/tools/check.sh main
FC_DIR=~/formal-conjectures bash lefttosolve/tools/check.sh support
```

`FC_DIR`은 핀 커밋 체크아웃에서 `lake exe cache get && lake build
FormalConjectures.Millennium.PvsNP`까지 끝난 상태여야 한다. CI는 같은 것을
`$RUNNER_TEMP/formal-conjectures`에 준비하고, 이전 워크플로우들이 쓰던 캐시 키
(`structural-pnp-v1-<os>-<pin>`)를 그대로 재사용한다.

## 에르되시 64번(에르되시–걔르파시) 프로브

`support/Erdos64Probe.lean`은 import 없이 코어 Lean만 쓴다(`decide`로 커널 계산).

* `probe_four` — 4개 꼭짓점의 모든 그래프(2^6개) 중 최소차수 ≥ 3인 것에는 반드시 4-사이클이 있다.
  (n=5·6은 `decide`의 재귀 깊이 한도 때문에 이 파일에서 닫지 않고, 아래 Python 탐색이 맡는다.)
* `petersen_no_four_cycle` — 페테르센 그래프(3-정규, 둘레 5)는 4-사이클이 없다. 반례 후보 1호.
* `petersen_eight_cycle` — 그러나 8-사이클 0-1-2-3-4-9-7-5-0을 가진다. 그래서 반례가 아니다.

전체 탐색은 `downloads/erdos_64_solve.py`(순서 열거 + `bench_eth_hybrid` 성분 분해 #SAT)와
`downloads/erdos_probe_search.py`(저장소 CNF 솔버로 4-사이클 제외 + 8-사이클 CEGAR)가 맡는다.
결과: n ≤ 15까지 반례 0건(n=10~15는 UNSAT). 문헌의 반례 하한은 17개 꼭짓점(일반), 30개(3-정규)이므로
이 솔버 범위로는 개방된 영역에 닿지 않는다 — 반증이 아니라 정직한 탐색 한계다.

## 검증 결과

2026-12-07 실행 [47823521876](https://github.com/kdurepo/math/actions/runs/47823521876)에서
두 잡 모두 `success`:

* `P vs NP artifact` — 정적 게이트 `{"ok": true}`, 컴파일 83초, 감사 11건 전부
  `[Classical.choice, Quot.sound, propext]`. `sorryAx` 0건, Lean error 0건.
* `Strong reduction support files` — 두 파일 게이트 통과, 감사 9건. 가장 깨끗한 것부터
  `StrongReduction.unitChain_satisfiable -> []`(공리 0개), `unitChain_restricted_poly`·
  `costPath`·`strongReduce_sat`·`unitChain_unconditional_poly` 등은 `[propext, Quot.sound]`,
  `StrongReductionAuto`의 `unitChain_*` 계열은 `[Classical.choice, Quot.sound, propext]`.

## 이번 정리에서 바뀐 것

* 워크플로우 28개 → 2개: `lefttosolve-lean-verify.yml`(Lean 검증)과 `test.yml`(main용
  파이썬 SAT 정확성 테스트, 초록불 유지). 나머지 27개는 이 브랜치에서 **비활성화**했다
  (`disabled_manually`, `gh workflow disable`).
* 워크플로우 파일 자체는 웹 UI에서 한 번 설치해야 한다. 이 저장소에 푸시하는 GitHub App에
  `workflows` 권한이 없어서 `.github/workflows/` 아래 파일의 추가·삭제를 푸시로 할 수 없기
  때문이다. 그래서 내용이 같은 사본을 `lefttosolve/lefttosolve-lean-verify.yml`에 두었고,
  웹 UI에서 `.github/workflows/lefttosolve-lean-verify.yml`로 한 번 붙여넣으면 된다. 같은
  이유로 27개 파일의 **삭제**도 아직 커밋할 수 없다 — 권한이 있는 세션(웹 UI 또는 로컬
  git)에서 지우면 되고, 그때까지는 비활성 상태로 실행되지 않는다.
* `research/AllSATProofsIntegrated.lean`에서 진단용 `example : True` 블록 6개(주석 포함 147줄)를
  제거했다. `run_tac` + `Lean.Elab.Tactic`으로 목표를 조작하고 `trace`로 문자열을 찍던
  블록으로, 어떤 정리도 증명하지 않으며(전부 `trivial`로 끝난다) 게이트가 금지하는 수단을
  쓰고 있었다. 제거로 컴파일 시간도 줄었다.
* `downloads/`에만 있던 `StrongReductionAuto.lean`, `HotSATReduction.lean`을 `support/`로
  들여왔다. 원본과 다른 점은 `#eval`/`#print` 진단줄과 `set_option linter.*` 두 줄을 뺀 것
  뿐이며, 공리 감사는 `check.sh`가 따로 붙인다.
