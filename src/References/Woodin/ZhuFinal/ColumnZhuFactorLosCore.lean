import ColumnFactorLosCore
import ColumnZhuLargeTruth
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include ZE in
/-- Actual bounded Łoś in the Mostowski-collapsed positive-product
carrier. All truth sets are formed in the genuine ground ZF model;
existential witnesses are actual ground sections, selected by the
least ordinal code from (S,x). No full AC, no extension DC, no
external well-foundedness. -/
theorem zhu_factor_los_core (e : FullMap M E) {w R S V F X P L o : M.Domain}
    {H Q h B : E.Domain}
    (real : Baire_d J w R) (ord : ∀ a,M.mem a S → M.IsOrdinal a)
    (pc : ZhuBodyLaw R P (fun p=>E.mem (e.map p) H))
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (secs : RelSectionSet R F V X)
    (car : ∀ x Y,Rd_entry_d x Y F → BoundFactorCarrier (M:=M) S x V Y)
    (trans : ∀ x Y,Rd_entry_d x Y F → M.TransitiveSet Y)
    (ffam : ∀ x,M.mem x R → ∃ Y,Rd_entry_d x Y F ∧ M.mem o Y)
    (read : FactorCollapseRead e X H Q h B)
    {n : Nat} (p : BoundedCore n) (fs : Fin n→M.Domain) (a : Fin n→E.Domain)
    (vals : ∀ i, FactorValue e Q h (fs i) (a i)) (free : FreeVarId→E.Domain) :
    GroundLarge (fun q=>E.mem (e.map q) H) (GroundTruthAt p.form fs) ↔
      Formula.satisfies (⟨a,free⟩ : Env E n) p.form := by
  let G : M.Domain→Prop := fun q=>E.mem (e.map q) H
  have sr q (qg : G q) := (pc.sub q (gen.proper q qg).1)
  have allf {n} {fs : Fin n→M.Domain} (old : ∀i,M.mem (fs i) X) : ∀i,Fn0_d R V (fs i) :=
    fun i=>((secs (fs i)).mp (old i)).1
  have both {A B : M.Domain→Prop} := large_truth_and
    (A:=A) (B:=B) (fun p q pq=>((order p q).mp pq).2.2) gen
  induction p with
  | truth =>
    rw [BoundedCore.form,Formula.satisfies_truth_iff]
    refine ⟨fun _=>True.intro,fun _=>?_⟩
    obtain ⟨q,qg⟩ := gen.inhabited
    refine ⟨q,qg,fun x xq=>?_⟩
    obtain ⟨u,ur⟩ := ground_truth_env (allf (fun i=>(read.bounds _ _ (vals i)).1)) (sr q qg x xq)
    exact ⟨u,ur,(Formula.satisfies_truth_iff _).mpr True.intro⟩
  | falsum =>
    rw [BoundedCore.form,Formula.satisfies_falsum_iff]
    refine ⟨?_,False.elim⟩
    rintro ⟨q,qg,qt⟩
    obtain ⟨x,xq⟩ := zhu_body_nonempty Z real pc (gen.proper q qg).1
    obtain ⟨u,ur,no⟩ := qt x xq
    exact (Formula.satisfies_falsum_iff _).mp no
  | mem i j =>
    change GroundLarge G (GroundTruthAt (BoundedCore.mem i j).form fs) ↔ E.mem (a i) (a j)
    exact (large_truth_congr sr (fun x xr=>ground_atom_mem Z
      (allf (fun t=>(read.bounds _ _ (vals t)).1)) xr i j)).trans
      (read.mem_read _ _ _ _ (vals i) (vals j)).symm
  | eq i j =>
    change GroundLarge G (GroundTruthAt (BoundedCore.eq i j).form fs) ↔ _
    rw [BoundedCore.form,Formula.satisfies_extensionalEq_iff_eq ZE.1]
    exact (large_truth_congr sr (fun x xr=>ground_atom_eq Z
      (allf (fun t=>(read.bounds _ _ (vals t)).1)) xr i j)).trans
      (read.eq_read _ _ _ _ (vals i) (vals j)).symm
  | neg p ih =>
    change GroundLarge G (GroundTruthAt (.neg p.form) fs) ↔ _
    rw [BoundedCore.form,Formula.satisfies_neg_iff]
    exact (large_truth_congr sr (fun x xr=>ground_truth_neg Z
      (allf (fun t=>(read.bounds _ _ (vals t)).1)) xr)).trans
      ((zhu_large_truth_not Z real pc order gen (ground_truth_set Z p.closed fs R)).trans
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
      obtain ⟨g,gX,wit⟩ := ground_bounded_witness Z p.closed i real ord secs car trans ffam old (sr q qg) hit
      obtain ⟨b,bB,gb⟩ := read.total g gX
      let gs : Fin (_+1) → M.Domain := fun i=>fin_cases g fs i
      let ba : Fin (_+1) → E.Domain := fun i=>fin_cases b a i
      have vv (t : Fin (_+1)) : FactorValue e Q h (gs t) (ba t) := by
        refine Fin.cases ?_ (fun j=>?_) t
        · exact gb
        · exact vals j
      have al := allf (fun t=> (read.bounds _ _ (vv t)).1)
      have yes x (xq : M.mem x q) := (ground_truth_conj Z al (sr q qg x xq)).mp (wit x xq)
      have bm : E.mem b (a i) := (read.mem_read g (fs i) b (a i) gb (vals i)).mpr
        ⟨q,qg,fun x xq=>(ground_atom_mem Z al (sr q qg x xq) 0 i.succ).mp (yes x xq).1⟩
      exact ⟨b,bm,(ih gs ba vv).mp ⟨q,qg,fun x xq=>(yes x xq).2⟩⟩
    · rintro ⟨b,bm,body⟩
      have bB := read.trans _ (read.bounds _ _ (vals i)).2 b bm
      obtain ⟨g,gX,gb⟩ := read.onto b bB
      let gs : Fin (_+1) → M.Domain := fun i=>fin_cases g fs i
      let ba : Fin (_+1) → E.Domain := fun i=>fin_cases b a i
      have vv (t : Fin (_+1)) : FactorValue e Q h (gs t) (ba t) := by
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
        (((secs g).mp gX).1) (sr q qg x xq) (hit x xq)⟩

#print axioms zhu_factor_los_core
end UltimateL.RouteCol
