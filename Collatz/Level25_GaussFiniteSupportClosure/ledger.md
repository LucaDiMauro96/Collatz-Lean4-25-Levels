1. OPEN [goal]: Realizzazione verificata del Level 25 con coerenza dei prefissi, fuga dei suffissi, rigidità periodica, equivalenza FSNT e maestro condizionato — problem.md
2. OPEN: Verità aritmetica di FiniteSupportNonTrapping — problem.md
3. OPEN: Verità aritmetica di NoCompensatedDropWindow — problem.md
4. PROVED: Coerenza dei prefissi di Gauss per induzione inversa sul suffisso, con bound canonici e orbita traslata — ultramath:smy1sxyvx/m3
5. PROVED: Supporto aritmetico uniforme per size-shell, divisibilità positiva, cast esatti e potenze, con certificati avversari — ultramath:smy1sxyvx/m7
6. PROVED: Toolkit di congruenza delle parole di parità, iniettività canonica e trasporto affine additivo — ultramath:smy1sxyvx/m1
7. PROVED: Fuga uniforme dei suffissi tutti veri alla soglia rafforzata m≥k+L+1, quindi alla soglia richiesta m≥3k+L+2 — ultramath:smy1sxyvx/m2
8. PROVED: Equivalenza fra FSNT e la forma dinamica uniforme per L≥13, con i casi L=2..12 chiusi dal certificato 4096 e cutoff 1660; maestro condizionato nelle due interfacce — ultramath:smy1sxyvx/m5
- checkpoint after #8: progress
9. PROVED: Rigidità uniforme delle parole periodiche TT/TTF/TFT/FTT: 2^k divide R(w)+d, fuga dalle fasce, formule esatte e certificati kernel fino a k=12 — ultramath:smy1sxyvx/m4
10. PROVED: Audit avversario indipendente A–D con contromodelli esatti, soglie sharp, certificati periodici e controllo della forma dinamica FSNT — ultramath:smy1sxyvx/m8
11. PROVED #1: Realizzazione verificata del Level 25 che integra #4, #5, #6, #7, #8, #9 e #10, con maestro condizionato e frontiere non affermate — CollatzGaussClosure.lean
12. CHECK #11 [lean]: PASS: build diretta, lake env lean e lake build Collatz (8732 job), 644/644 assiomi standard e 196/196 controlli pubblici — checks/12-lean.md
13. CHECK #11 [compute]: PASS: prefissi, congruenze, suffissi sharp, periodici fino a k=12 e casi bassi FSNT ri-calcolati; nessuna frontiera globale inferita — checks/12-compute.md
14. CHECK #11 [model]: PASS: audit indipendente m6 sul sorgente esatto, 30/30 controlli e 14/14 mutation test; nessun gap e frontiere OPEN — checks/12-model.md
