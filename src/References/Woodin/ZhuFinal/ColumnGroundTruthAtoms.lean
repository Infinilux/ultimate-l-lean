import ColumnFactorCollapseRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem ground_atom_mem {n} {fs : Fin n→M.Domain} {R V x : M.Domain}
    (all : ∀i,Fn0_d R V (fs i)) (xr : M.mem x R) (i j : Fin n) :
    GroundTruthAt (BoundedCore.mem i j).form fs x ↔
    ∃ y z,Rd_entry_d x y (fs i) ∧ Rd_entry_d x z (fs j) ∧ M.mem y z := by
  obtain ⟨u,ur⟩ := ground_truth_env all xr
  rw [ground_truth_read Z all ur]
  change Formula.satisfies _ (.mem (.bound i) (.bound j)) ↔ _
  rw [Formula.satisfies_mem_iff]
  change M.mem (u i) (u j) ↔ _
  exact ⟨fun h=>⟨u i,u j,ur i,ur j,h⟩,fun ⟨y,z,yi,zj,h⟩=>
    (fn0_function_l K (all i)).1.2 x y _ yi (ur i) ▸
    (fn0_function_l K (all j)).1.2 x z _ zj (ur j) ▸ h⟩

include Z in
theorem ground_atom_eq {n} {fs : Fin n→M.Domain} {R V x : M.Domain}
    (all : ∀i,Fn0_d R V (fs i)) (xr : M.mem x R) (i j : Fin n) :
    GroundTruthAt (BoundedCore.eq i j).form fs x ↔
    ∃ y,Rd_entry_d x y (fs i) ∧ Rd_entry_d x y (fs j) := by
  obtain ⟨u,ur⟩ := ground_truth_env all xr
  rw [ground_truth_read Z all ur]
  change Formula.satisfies _ (Formula.extensionalEq (.bound i) (.bound j)) ↔ _
  rw [Formula.satisfies_extensionalEq_iff_eq Z.1]
  change u i=u j ↔ _
  exact ⟨fun e=>⟨u i,ur i,e.symm ▸ ur j⟩,fun ⟨y,yi,yj⟩=>
    ((fn0_function_l K (all i)).1.2 x y _ yi (ur i)).symm.trans
    ((fn0_function_l K (all j)).1.2 x y _ yj (ur j))⟩

include Z in
theorem ground_truth_neg {n} {fs : Fin n→M.Domain} {R V x : M.Domain} {p : Formula 1 n}
    (all : ∀i,Fn0_d R V (fs i)) (xr : M.mem x R) :
    GroundTruthAt (.neg p) fs x ↔ ¬ GroundTruthAt p fs x := by
  obtain ⟨u,ur⟩ := ground_truth_env all xr
  rw [ground_truth_read Z all ur,ground_truth_read Z all ur (p:=p),Formula.satisfies_neg_iff]

include Z in
theorem ground_truth_conj {n} {fs : Fin n→M.Domain} {R V x : M.Domain} {p q : Formula 1 n}
    (all : ∀i,Fn0_d R V (fs i)) (xr : M.mem x R) :
    GroundTruthAt (.conj p q) fs x ↔ GroundTruthAt p fs x ∧ GroundTruthAt q fs x := by
  obtain ⟨u,ur⟩ := ground_truth_env all xr
  rw [ground_truth_read Z all ur,ground_truth_read Z all ur (p:=p),ground_truth_read Z all ur (p:=q),Formula.satisfies_conj_iff]

include Z in
theorem ground_truth_ex_reverse {n} {fs : Fin n→M.Domain} {h : M.Domain}
    {x R V : M.Domain} {p : Formula 1 (n+1)} {k : Fin n}
    (all : ∀i,Fn0_d R V (fs i)) (hf : Fn0_d R V h) (xr : M.mem x R)
    (yes : GroundTruthAt (.conj (.mem .newest (.bound k.succ)) p) (fin_cases h fs) x) :
    GroundTruthAt (Formula.existsMem (.bound k) p) fs x := by
  obtain ⟨u,ur⟩ := ground_truth_env all xr
  obtain ⟨y,_,xy⟩ := hf.2.1 x xr
  have tot i : Fn0_d R V (fin_cases h fs i) := Fin.cases hf all i
  have rd i : Rd_entry_d x (fin_cases y u i) (fin_cases h fs i) := Fin.cases xy ur i
  obtain ⟨ym,body⟩ := (Formula.satisfies_conj_iff _ _ _).mp ((ground_truth_read Z tot rd).mp yes)
  refine ⟨u,ur,(Formula.satisfies_existsMem_iff _ _ _).mpr ⟨y,?_,?_⟩⟩
  · exact (Formula.satisfies_mem_iff _ _ _).mp ym
  · exact body
#print axioms ground_truth_ex_reverse
end UltimateL.RouteCol
