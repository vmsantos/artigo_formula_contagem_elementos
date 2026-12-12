# Uma Fórmula Combinatória para Contagem de Elementos Lineares em Grades Retangulares: Derivação e Aplicações

## Resumo
Este artigo apresenta uma fórmula combinatória para calcular o número de elementos lineares (como palitos, juntas ou vigas) em estruturas retangulares compostas por quadrados unitários. A expressão `[(x^2 + x) + (y^2 + y)] - (y - x)^2` é derivada a partir de princípios básicos de contagem e simplificada para `x + y + 2xy`. Aplicações em construção civil (cálculo de rejunte, vigas e barras) são discutidas com rigor matemático. As identidades, as contagens e os exemplos numéricos foram verificados formalmente em Lean 4 com a biblioteca Mathlib.

## Materiais complementares
- **Calculadora**: [contagem de elementos e volume de rejunte](https://vmsantos.github.io/artigo_formula_contagem_elementos/calculadora/), com a estimativa da Seção 4.1, o refinamento com os cruzamentos e a margem de desperdício.
- **Vídeo**: [demonstração visual em 42 segundos](manim/video/formula-contagem.mp4), feita com Manim; as cenas estão em [`manim/`](manim/).
- **Formalização**: as provas em Lean 4 com a biblioteca Mathlib estão em [`lean/`](lean/).

## 1. Introdução
Estruturas retangulares compostas por quadrados unitários aparecem em diversos contextos, como grades de palitos, revestimentos de azulejos e treliças. Este artigo deriva uma fórmula geral para contar o número de elementos lineares nessas estruturas, partindo de um caso específico (grade `5 × 4` de palitos) e generalizando para aplicações práticas. A fórmula é apresentada em sua forma original e simplificada, com demonstrações algébricas rigorosas.

## 2. Derivação a Partir de um Caso Específico: Grade `5 × 4`
Considere uma grade retangular de quadrados unitários formada por palitos, com `x = 5` colunas e `y = 4` linhas. Cada quadrado é delimitado por palitos de comprimento unitário.

### 2.1 Contagem Direta dos Palitos
- **Palitos horizontais**: Existem `y + 1 = 5` linhas horizontais, cada uma com `x = 5` palitos.  
  Total: `5 × 5 = 25`.
- **Palitos verticais**: Existem `x + 1 = 6` linhas verticais, cada uma com `y = 4` palitos.  
  Total: `6 × 4 = 24`.
- **Total de palitos**: `25 + 24 = 49`.

### 2.2 Generalização para uma Grade `x × y`
Para uma grade com `x` colunas e `y` linhas:
- Palitos horizontais: `(y + 1)x`
- Palitos verticais: `(x + 1)y`
- Total de palitos:
```math
N = x(y + 1) + y(x + 1) = 2xy + x + y \tag{1}
```
Essa contagem é clássica. A mesma decomposição em palitos horizontais e verticais aparece na solução do problema 22 do AMC 8 de 2013, uma grade de `60 × 32` palitos [AoPS 2013]. Em teoria dos grafos, `N` é o número de arestas do grafo grade `P_{x+1} □ P_{y+1}`, que tem `2mn - m - n` arestas para `m = x + 1` e `n = y + 1` vértices por lado [MathWorld]. No caso quadrado, `N(n, n) = 2n(n + 1)` é a sequência A046092 da OEIS, cujo comentário a descreve como o número de arestas de uma grade `n × n` [OEIS A046092].

## 3. Derivação da Fórmula Original
A expressão abaixo foi divulgada pela imprensa em 2025 com o nome de "fórmula Kessler". Segundo as matérias, ela foi criada por um estudante de 11 anos do Distrito Federal a partir de uma questão da OBMEP sobre palitos em quadrados, testada depois em retângulos e validada por professores do Departamento de Matemática da Universidade de Brasília [Correio Braziliense 2025; Metrópoles 2025; IME-USP 2025]. Até a data desta revisão, não encontramos publicação acadêmica dela. Este artigo parte dessa expressão:
```math
F = [(x^2 + x) + (y^2 + y)] - (y - x)^2
```
Expandindo os termos:
```math
F = x^2 + x + y^2 + y - (y^2 - 2xy + x^2) = x^2 + x + y^2 + y - y^2 + 2xy - x^2 = x + y + 2xy
```
Que é idêntica à Equação (1). Portanto, `F = N`.

**Domínio da identidade.** A identidade vale para quaisquer inteiros `x` e `y`. Ela deixa de valer se a conta for feita com números naturais e subtração truncada (em que `4 - 5 = 0`, como em tipos sem sinal de muitas linguagens de programação): quando `x > y`, a parcela `(y - x)` vira `0` e o resultado sai maior que `N`. No próprio exemplo da Seção 2 (`x = 5`, `y = 4`), a conta truncada dá `50` em vez de `49`. Com naturais, a identidade vale exatamente quando `x ≤ y`. Para avaliar `F` sem esse risco, calcule em inteiros ou use a distância `|y - x|` no lugar de `(y - x)`.

### 3.1 Interpretação Combinatória
Aplicando a Equação (1) a uma grade quadrada `x × x`:
```math
N(x, x) = 2x^2 + 2x = 2(x^2 + x)
```
Logo `x^2 + x` é a metade dos palitos de uma grade quadrada `x × x`, e `y^2 + y` é a metade dos palitos de uma grade quadrada `y × y`. Além disso, pela Equação (1):
```math
N(x, x) + N(y, y) - 2N(x, y) = 2(y - x)^2
```
Juntando as duas igualdades:
```math
F = \frac{N(x, x) + N(y, y)}{2} - (y - x)^2
```
Ou seja, a forma original parte da média das contagens das grades quadradas `x × x` e `y × y` e subtrai `(y - x)^2`, que é exatamente quanto essa média excede a contagem da grade `x × y`. Quando `x = y`, a correção é nula. No exemplo `5 × 4`: `N(5, 5) = 60`, `N(4, 4) = 40`, a média é `50` e `50 - 1 = 49`.

## 4. Generalização para Aplicações Práticas
### 4.1 Cálculo de Rejunte em Revestimentos
Para azulejos quadrados de lado `L`:
- `x`: número de azulejos na horizontal.
- `y`: número de azulejos na vertical.
- Comprimento total das juntas (rejunte), contando também as juntas da borda:
```math
L_{\text{total}} = L \cdot (2xy + x + y)
```
- Volume de rejunte, como estimativa (com largura `w` e profundidade `p`):
```math
V = w \cdot p \cdot L \cdot (2xy + x + y)
```
**Exemplo**: Para uma parede com `x = 10` azulejos de `0,3` m, `y = 8` azulejos, `w = 0,01` m, `p = 0,01` m:
```math
L_{\text{total}} = 0,3 \cdot (2 \cdot 10 \cdot 8 + 10 + 8) = 0,3 \cdot 178 = 53,4 \text{ m}
```
```math
V = 0,01 \cdot 0,01 \cdot 53,4 = 0,00534 \text{ m}^3 = 5,34 \text{ litros}
```
Adicionando 10% para desperdício: `5,34 × 1,1 = 5,874 ≈ 5,87` litros.

#### Refinamento: os cruzamentos das juntas
A estimativa acima trata cada junta como um canal de comprimento `L`, o lado da peça. Com isso ela deixa de fora os quadradinhos `w × w` onde as juntas se cruzam: não há contagem dupla, há uma omissão. Supondo peças quadradas, juntas de largura `w` também em toda a borda e profundidade constante `p`, o painel ocupa `[xL + (x + 1)w] × [yL + (y + 1)w]`, e a área de rejunte é essa área menos a área das peças:
```math
A = [xL + (x + 1)w] \cdot [yL + (y + 1)w] - xyL^2 = w \cdot L \cdot (2xy + x + y) + w^2 (x + 1)(y + 1)
```
O primeiro termo é o da estimativa; o segundo são os `(x + 1)(y + 1)` cruzamentos. O volume refinado é:
```math
V_{\text{ref}} = p \cdot A = V + p \cdot w^2 \cdot (x + 1)(y + 1)
```
**Exemplo** (mesma parede): há `11 × 9 = 99` cruzamentos, que somam `0,01·0,01²·99 = 0,000099` m³.
```math
V_{\text{ref}} = 0,00534 + 0,000099 = 0,005439 \text{ m}^3 = 5,439 \text{ litros}
```
A estimativa fica `0,099` litro abaixo, cerca de 1,8% do volume refinado, e a margem de 10% cobre essa diferença (`5,874 ≥ 5,439`). Aplicando a margem ao volume refinado: `5,439 × 1,1 = 5,9829 ≈ 5,98` litros.

Observação: medir cada junta de eixo a eixo (comprimento `L + w`) não resolve, porque aí os cruzamentos passam a ser contados a mais, com excesso de `p·w²·(xy - 1)`. No exemplo, esse cálculo daria `0,005518` m³.

### 4.2 Vigas e Barras em Estruturas
Para uma treliça retangular com `x` vãos na horizontal e `y` na vertical (isto é, `y + 1` linhas de vigas horizontais e `x + 1` linhas de vigas verticais), formada por barras de comprimento `L`:
- Número total de barras: `2xy + x + y`
- Comprimento total de material: 
```math
L_{\text{total}} = L \cdot (2xy + x + y)
```
**Exemplo**: Para `x = 10`, `y = 8`, `L = 2` m:
```math
L_{\text{total}} = 2 \cdot (2 \cdot 10 \cdot 8 + 10 + 8) = 2 \cdot 178 = 356 \text{ m}
```

### 4.3 Adaptações para Não Unitariedade
Se os elementos forem retangulares, com dimensões `a × b` (`a` na horizontal, `b` na vertical):
- Ajuste: `x = X/a`, `y = Y/b`, onde `X` e `Y` são as dimensões totais da estrutura, supondo que `a` divide `X` e `b` divide `Y`.
- Os `x(y + 1)` segmentos horizontais medem `a` cada um, e os `y(x + 1)` segmentos verticais medem `b`. O comprimento total é então:
```math
L_{\text{total}} = a \cdot x(y + 1) + b \cdot y(x + 1) = (a + b)xy + ax + by
```
- Em termos das dimensões totais:
```math
L_{\text{total}} = XY \left(\frac{1}{a} + \frac{1}{b}\right) + X + Y
```
Com `a = b = L`, a expressão volta a ser `L·(2xy + x + y)`, a da Seção 4.1.

**Exemplo**: um único elemento `2 × 2` (`X = Y = 2`, `x = y = 1`) dá `4·(1/2 + 1/2) + 2 + 2 = 8`, que é o seu perímetro.

Limitações: o modelo ignora a largura das juntas, e quando `a` não divide `X` (ou `b` não divide `Y`) há peças cortadas que a fórmula não conta.

## 5. Conclusão
A fórmula `[(x^2 + x) + (y^2 + y)] - (y - x)^2` fornece uma expressão compacta e matematicamente elegante para problemas de contagem linear em estruturas retangulares. Sua derivação a partir de princípios combinatórios e sua aplicabilidade em contextos práticos destacam sua utilidade. A identidade deve ser avaliada em inteiros, e a generalização para elementos não unitários exige pesar cada segmento pelo seu próprio comprimento (Seção 4.3). Para o rejunte, a fórmula serve como estimativa, e o modelo com cruzamentos dá o volume com mais precisão. Com esses cuidados, a fórmula é uma ferramenta versátil para engenheiros e matemáticos.

## Revisão (dezembro de 2026)
Uma formalização em Lean 4 com a biblioteca Mathlib (diretório `lean/` deste repositório) verificou as contagens e os exemplos e levou às seguintes correções em relação à versão anterior:
- **Seção 3**: acrescentado o domínio da identidade. Ela vale em inteiros; com naturais e subtração truncada falha quando `x > y`.
- **Seção 3.1**: a interpretação anterior ("`x^2 + x` são os palitos horizontais se cada quadrado fosse independente") não confere, pois `xy` quadrados independentes teriam `4xy` palitos. Foi substituída pela leitura com grades quadradas.
- **Seção 4.1**: o modelo original foi mantido como estimativa, e o refinamento com os cruzamentos das juntas foi acrescentado. O valor com margem passou a ser escrito como `5,874 ≈ 5,87` litros.
- **Seção 4.2**: `x` e `y` contam vãos, não vigas.
- **Seções 2.2 e 3 e Referências**: acrescentadas as fontes da contagem clássica (AMC 8, MathWorld, OEIS) e da origem pública da forma `[(x^2 + x) + (y^2 + y)] - (y - x)^2`, a "fórmula Kessler" divulgada em 2025.
- **Seção 4.3**: a versão anterior dava `L_total = a·b·(2·(X/a)·(Y/b) + X/a + Y/b) = 2XY + aY + bX`. A simplificação algébrica está certa, mas o fator `a·b` é uma área, e o resultado tem dimensão de área, não de comprimento: para um elemento `2 × 2` ele dá `16`, enquanto o perímetro é `8`. As duas expressões coincidem quando `a = b = 1`, o que explica por que o erro não aparece com elementos unitários.

## Referências
- Graham, R. L., Knuth, D. E., Patashnik, O. (1994). *Concrete Mathematics*. Addison-Wesley.
- Engel, A. (1998). *Problem-Solving Strategies*. Springer.
- de Moura, L., Ullrich, S. (2021). The Lean 4 Theorem Prover and Programming Language. *CADE-28*, Springer.
- The mathlib Community (2020). The Lean Mathematical Library. *CPP 2020*, ACM.
- [AoPS 2013] Art of Problem Solving. 2013 AMC 8 Problems/Problem 22. https://artofproblemsolving.com/wiki/index.php/2013_AMC_8_Problems/Problem_22 (acesso em 11/12/2026).
- [MathWorld] Weisstein, E. W. Grid Graph. *MathWorld*, Wolfram Research. https://mathworld.wolfram.com/GridGraph.html (acesso em 11/12/2026).
- [OEIS A046092] OEIS Foundation. A046092: 4 times triangular numbers, a(n) = 2n(n+1). *The On-Line Encyclopedia of Integer Sequences*. https://oeis.org/A046092 (acesso em 11/12/2026).
- [Correio Braziliense 2025] O brasiliense de 11 anos que criou fórmula reconhecida por doutores da UnB. *Correio Braziliense*, Eu Estudante, ago. 2025. https://www.correiobraziliense.com.br/euestudante/educacao-basica/2025/08/7236101-o-brasiliense-de-11-anos-que-criou-formula-reconhecida-por-doutores-da-unb.html
- [Metrópoles 2025] Menino de 11 anos cria fórmula matemática e impressiona especialistas. *Metrópoles*, 12 nov. 2025. https://www.metropoles.com/vida-e-estilo/menino-de-11-anos-cria-formula-matematica-e-impressiona-especialistas
- [IME-USP 2025] Talento mirim da matemática visita o IME-USP. Instituto de Matemática e Estatística da USP, 10 dez. 2025. https://www.ime.usp.br/talento-mirim-da-matematica-visita-o-ime-usp/
