# GAP nel claim #8: dominio finitario non positivo

La precedente copia definiva la forte `FinitaryCarryObstruction` su ogni `IsFinitaryProgram z`, zero incluso.
Questo rende l'ipotesi insoddisfabile: `acceleratedStep 0 = 0`, quindi per il periodo positivo `p = 1` si ha
`orbit2Adic (natTo2Adic 0) 1 = natTo2Adic 0`; inoltre zero è diverso da `natTo2Adic 1` e `natTo2Adic 2` per
iniettività. Dunque `NontrivialPeriodic (natTo2Adic 0)` è vero, mentre l'ipotesi richiedeva la sua negazione.

La chiusura condizionata era quindi vacua, benché kernel-compilante. La riparazione richiede che tanto
`FinitaryCarryObstruction` quanto `FinitaryCycleExclusion` quantifichino su `IsPositiveFinitaryProgram`; la prova
dei cicli usa già la positività del punto naturale. Va aggiunto un test kernel esplicito per il periodo di zero.
