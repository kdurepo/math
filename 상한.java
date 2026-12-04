public class Main {

    static long solve(int[][] clauses, int[] values, int n) {

        int selected = -1;
        boolean changed = true;

        while (changed) {
            changed = false;
            selected = -1;

            for (int i = 0; i < clauses.length; i++) {

                boolean satisfied = false;
                int unknown = 0;
                int last = 0;

                for (int j = 0; j < clauses[i].length; j++) {

                    int x = clauses[i][j];
                    int v = x > 0 ? x : -x;

                    if (values[v] == 0) {
                        unknown++;
                        last = x;
                    } else if (
                        (x > 0 && values[v] == 1) ||
                        (x < 0 && values[v] == -1)
                    ) {
                        satisfied = true;
                        break;
                    }
                }

                if (satisfied)
                    continue;

                if (unknown == 0)
                    return 0;

                if (unknown == 1) {
                    int v = last > 0 ? last : -last;
                    values[v] = last > 0 ? 1 : -1;
                    changed = true;
                } else {
                    selected = last > 0 ? last : -last;
                }
            }
        }

        if (selected == -1) {
            long count = 1;

            for (int i = 1; i <= n; i++) {
                if (values[i] == 0)
                    count *= 2;
            }

            return count;
        }

        int[] left = new int[n + 1];
        int[] right = new int[n + 1];

        for (int i = 0; i <= n; i++) {
            left[i] = values[i];
            right[i] = values[i];
        }

        left[selected] = 1;
        right[selected] = -1;

        return solve(clauses, left, n)
             + solve(clauses, right, n);
    }

    public static void main(String[] args) {

        int n = args.length + 4;
        int[][] clauses = new int[n - 2][3];

        for (int i = 0; i < n - 2; i++) {
            clauses[i][0] = i + 1;
            clauses[i][1] = -(i + 2);
            clauses[i][2] = i + 3;
        }

        int[] values = new int[n + 1];

        System.out.println(solve(clauses, values, n));
    }
}
