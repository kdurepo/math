public class Main {

    public static long reduce(int n, int m, int budget) {

        if (n < 0 || m < 0 || budget < 0)
            return 0;

        long cost = 0;

        int a = m;

        while (a > 0) {
            a--;
            cost += 14;
        }

        int i = n;

        while (i > 0) {

            int j = n;

            while (j > 0) {
                j--;
                cost++;
            }

            int q = i;

            if (q > budget)
                q = budget;

            while (q > 0 && budget > 0) {
                q--;
                budget--;
                cost += 14;
            }

            i--;
        }

        int k = n;

        while (k > 0) {
            k--;
            cost++;
        }

        return cost;
    }

    public static void main(String[] args) {

        int n = args.length;

        if (n > 46340)
            return;

        reduce(n, 4 * n, n * n);
    }
}