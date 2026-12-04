import random


class Node:
    __slots__ = ("var_id", "children")

    def __init__(self, var_id=None, children=None):
        self.var_id = var_id      # 변수 번호 (정수 ID), AND 게이트면 None
        self.children = children  # [(Node포인터, is_negated), ...]


class KSatPointerAIG:
    def __init__(self, num_vars):
        # 변수 1 ~ num_vars 에 대한 노드 포인터를 O(1) 배열로 미리 확보
        self.var_nodes = [None] + [Node(var_id=i) for i in range(1, num_vars + 1)]

    def build_ksat(self, clauses):
        """
        clauses: [[1, -2, 3], [-1, 4, -5], ...] 형태의 k-SAT 리스트
        양수는 긍정 리터럴, 음수는 부정(~) 리터럴
        """
        and_kids = []

        for clause in clauses:
            # OR(l_1, l_2, ..., l_k) == -AND(-l_1, -l_2, ..., -l_k)
            # 리터럴의 부호만 반전(lit > 0 이면 neg=True)해서 포인터 튜플 생성
            neg_kids = [
                (self.var_nodes[abs(lit)], lit > 0)
                for lit in clause
            ]
            # 절 하나당 AND 노드 1개 생성, 최상위 부정 플래그 True로 연결
            clause_node = Node(children=neg_kids)
            and_kids.append((clause_node, True))

        # 모든 절을 최상위 AND 노드 하나로 결합
        return (Node(children=and_kids), False)


# 1. 절(Clause) 개수가 n개인 무작위 k-SAT 입력 생성 (기본 k=3)
def make_input(n, k=3):
    m = max(1, int(n))
    # 3-SAT 상전이 임계비율(약 4.26)에 맞춘 변수 개수 설정
    num_vars = max(k, int(m / 4.26) + 1)

    clauses = []
    for _ in range(m):
        vars_picked = random.sample(range(1, num_vars + 1), k)
        clause = [v if random.random() < 0.5 else -v for v in vars_picked]
        clauses.append(clause)

    return (num_vars, clauses)


# 2. 마지막 함수: k-SAT을 포인터 AND / -AND 트리로 변환하는 시간 측정
def run_ksat_pointer_aig(num_vars, clauses):
    aig = KSatPointerAIG(num_vars)
    return aig.build_ksat(clauses)
