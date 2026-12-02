# Math — exact SAT solver

기존 구조 축약, 단위 전파, 순수 리터럴, 독립 분해, 분리자 탐색 및 캐시를 유지합니다. XOR 기반 가상 fallback은 제거했습니다.

`solve(n, cnf)`는 실제 잔여 CNF를 탐색합니다. 반환값은 (True, 검증된 전체 모델), (False, {}), 또는 (None, {})입니다. None은 UNKNOWN이며 UNSAT이 아닙니다. 명시적 max_nodes 한도 또는 재귀 한계에서 발생할 수 있습니다. strict_exact=True는 노드 한도를 해제합니다.

실행:
```sh
python -m unittest -v test_solver
python main.py
```

benchmark_exact.json은 실제 실행시간과 Python 추적 메모리, SAT 증인 검증 및 작은 입력의 완전탐색 비교를 기록합니다. 큰 UNSAT 결과는 독립 증명서 검증을 하지 않습니다.

**중요:** 기존 bigO.pdf 및 bigO_data.json은 가상 연산 fallback을 포함한 과거 자료로서 실제 SAT 솔버의 복잡도 증거가 아닙니다. lean.txt 및 Test01.py, Test02.py는 별도 연구 자료이며 이번 수정의 검증 대상이 아닙니다. 일반 SAT의 준지수 또는 준다항 시간 보장은 주장하지 않습니다. 최악의 경우 지수 탐색과 지수 크기 캐시가 발생할 수 있습니다.
