for (int i = 0; i < N; i++) {
    for (int j = i; j < N; j++) {
        for (int k = i; k <= j; j++) {
            soma += l[k];
        }
        // SOMA 
        // [i, j]
        ans = max(soma, ans);
    }
}

int ans = 0;
for (int i = 0; i < N; i++) {
    int soma = 0;
    for (int j = i; j < N; j++) {
        soma += l[j];
        ans = max(ans, soma);
    }
}

Pra todo sufixo comecando em i 


pra qualquer lista l 
qualquer outra soma <= M

pra qualquer lista 
Existe uma soma = M



int rec(vector<int> &v) {
    return v[0] + rec(v[1::]);
}