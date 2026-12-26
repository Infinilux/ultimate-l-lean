import ColumnFixedBoundedWitness
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Native bounded Los for the genuine degree-ultrafilter over a single
fixed relative-model carrier; witness selection uses one fixed OD parameter. -/
theorem fixed_los_core {R V X H Q h B o z : M.Domain}
    (ultra : Maximal_d (ℳ:=M) R H)
    (space : M.IsFunctionSpace J X R V)
    (trans : M.TransitiveSet V) (ov : M.mem o V) (od : ∀y,M.mem y V→Ob_d z y)
    (read : FactorCollapseRead (factorId M) X H Q h B)
    {n : Nat} (p : BoundedCore n) (fs : Fin n→M.Domain) (a : Fin n→M.Domain)
    (vals : ∀ i, FactorValue (factorId M) Q h (fs i) (a i)) (free : FreeVarId→M.Domain) :
    GroundLarge (fun q=>M.mem q H) (GroundTruthAt p.form fs) ↔
      Formula.satisfies (⟨a,free⟩ : Env M n) p.form := by
  let G : M.Domain→Prop := fun q=>M.mem q H
  have sr q (qg : G q) := ultra.1.1 q qg
  have allf {n} {fs : Fin n→M.Domain} (old : ∀i,M.mem (fs i) X) : ∀i,Fn0_d R V (fs i) :=
    fun i=>fn0_of_function_l K ((space (fs i)).mp (old i))
  have both {A B : M.Domain→Prop} := large_filter_and (A:=A) (B:=B) ultra
  induction p with
  | truth =>
    rw [BoundedCore.form,Formula.satisfies_truth_iff]
    refine ⟨fun _=>True.intro,fun _=>?_⟩
    have qg := ultra.1.2.1
    let q := R
    refine ⟨q,qg,fun x xq=>?_⟩
    obtain ⟨u,ur⟩ := ground_truth_env (allf (fun i=>(read.bounds _ _ (vals i)).1)) (sr q qg x xq)
    exact ⟨u,ur,(Formula.satisfies_truth_iff _).mpr True.intro⟩
  | falsum =>
    rw [BoundedCore.form,Formula.satisfies_falsum_iff]
    refine ⟨?_,False.elim⟩
    rintro ⟨q,qg,qt⟩
    obtain ⟨x,xq⟩ := ultra.2.1 q qg
    obtain ⟨u,ur,no⟩ := qt x xq
    exact (Formula.satisfies_falsum_iff _).mp no
  | mem i j =>
    change GroundLarge G (GroundTruthAt (BoundedCore.mem i j).form fs) ↔ M.mem (a i) (a j)
    exact (large_truth_congr sr (fun x xr=>ground_atom_mem Z
      (allf (fun t=>(read.bounds _ _ (vals t)).1)) xr i j)).trans
      (read.mem_read _ _ _ _ (vals i) (vals j)).symm
  | eq i j =>
    change GroundLarge G (GroundTruthAt (BoundedCore.eq i j).form fs) ↔ _
    rw [BoundedCore.form,Formula.satisfies_extensionalEq_iff_eq Z.1]
    exact (large_truth_congr sr (fun x xr=>ground_atom_eq Z
      (allf (fun t=>(read.bounds _ _ (vals t)).1)) xr i j)).trans
      (read.eq_read _ _ _ _ (vals i) (vals j)).symm
  | neg p ih =>
    change GroundLarge G (GroundTruthAt (.neg p.form) fs) ↔ _
    rw [BoundedCore.form,Formula.satisfies_neg_iff]
    exact (large_truth_congr sr (fun x xr=>ground_truth_neg Z
      (allf (fun t=>(read.bounds _ _ (vals t)).1)) xr)).trans
      ((large_filter_not Z ultra (ground_truth_set Z p.closed fs R)).trans
      (not_congr (ih fs a vals)))
  | conj p q ih iq =>
    change GroundLarge G (GroundTruthAt (.conj p.form q.form) fs) ↔ _
    rw [BoundedCore.form,Formula.satisfies_conj_iff]
    exact (large_truth_congr sr (fun x xr=>ground_truth_conj Z
      (allf (fun t=>(read.bounds _ _ (vals t)).1)) xr)).trans
      (both.trans (and_congr (ih fs a vals) (iq fs a vals)))
  | ex i p ih =>
    change GroundLarge G (GroundTruthAt (Formula.existsMem (.bound i) p.form) fs) ↔ _
    rw [BoundedCore.form,Formula.satisfies_existsMem_iff]
    constructor
    · rintro ⟨q,qg,hit⟩
      have old t := (read.bounds _ _ (vals t)).1
      obtain ⟨g,gX,wit⟩ := fixed_bounded_witness Z p.closed i space trans ov od old (sr q qg) hit
      obtain ⟨b,bB,gb⟩ := read.total g gX
      let gs : Fin (_+1) → M.Domain := fun i=>fin_cases g fs i
      let ba : Fin (_+1) → M.Domain := fun i=>fin_cases b a i
      have vv (t : Fin (_+1)) : FactorValue (factorId M) Q h (gs t) (ba t) := by
        refine Fin.cases ?_ (fun j=>?_) t
        · exact gb
        · exact vals j
      have al := allf (fun t=> (read.bounds _ _ (vv t)).1)
      have yes x (xq : M.mem x q) := (ground_truth_conj Z al (sr q qg x xq)).mp (wit x xq)
      have bm : M.mem b (a i) := (read.mem_read g (fs i) b (a i) gb (vals i)).mpr
        ⟨q,qg,fun x xq=>(ground_atom_mem Z al (sr q qg x xq) 0 i.succ).mp (yes x xq).1⟩
      exact ⟨b,bm,(ih gs ba vv).mp ⟨q,qg,fun x xq=>(yes x xq).2⟩⟩
    · rintro ⟨b,bm,body⟩
      have bB := read.trans _ (read.bounds _ _ (vals i)).2 b bm
      obtain ⟨g,gX,gb⟩ := read.onto b bB
      let gs : Fin (_+1) → M.Domain := fun i=>fin_cases g fs i
      let ba : Fin (_+1) → M.Domain := fun i=>fin_cases b a i
      have vv (t : Fin (_+1)) : FactorValue (factorId M) Q h (gs t) (ba t) := by
        refine Fin.cases ?_ (fun j=>?_) t
        · exact gb
        · exact vals j
      have al := allf (fun t=> (read.bounds _ _ (vv t)).1)
      have memlarge := (read.mem_read g (fs i) b (a i) gb (vals i)).mp bm
      have left : GroundLarge G (GroundTruthAt (.mem .newest (.bound i.succ)) gs) :=
        (large_truth_congr sr (fun x xr=>ground_atom_mem Z al xr 0 i.succ)).mpr memlarge
      have right := (ih gs ba vv).mpr body
      have mid : GroundLarge G (GroundTruthAt (.conj (.mem .newest (.bound i.succ)) p.form) gs) :=
        (large_truth_congr sr (fun x xr=>ground_truth_conj Z al xr)).mpr (both.mpr ⟨left,right⟩)
      obtain ⟨q,qg,hit⟩ := mid
      exact ⟨q,qg,fun x xq=>ground_truth_ex_reverse Z (allf (fun t=>(read.bounds _ _ (vals t)).1))
        (fn0_of_function_l K ((space g).mp gX)) (sr q qg x xq) (hit x xq)⟩

#print axioms fixed_los_core
end UltimateL.RouteCol
