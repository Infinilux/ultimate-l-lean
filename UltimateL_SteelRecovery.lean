import UltimateL_SteelBranch
import UltimateL_SteelFullForced

/-! Recovery by separation from the transported descent test. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I w V P)
    (a : CountablePresentation CM order g)
local_alias "N" => ft_structure_l Z order g
local_alias "D" => extension_l M Z P U P J
local_alias "O" => ct_order_l Z carrier order
local_alias "CD" => preserves_zfc_l O CM g
local_alias "ZD" => preserves_zf_l O Z g
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l CM hw rank (Ct_carrier_d.refines_l I carrier) order g)
local_alias "ι" => {n : M.Domain // M.mem n w}
local_alias "e" => a.e.map
local_alias "j" => a.j
local_alias "i" => a.i.map
local_alias "re" => (fun n : ι => e n.val)
local_alias "rj" => (fun n : ι => j n.val)

/-- A homogeneous representation in the extension, at specified
completeness bounds. The support and predecessor map are ground sets.
Only the numbering of finite strings comes from the tower model. -/
def Source (w R T : M.Domain) (A : D.Domain) : Prop :=
  ∃ X p Q S G L, Fn0_d (M := M) X X p ∧ Labels (M := N) (j w) Q ∧
    M.IsPowerSetOf L P ∧ Fn0_d (M := D) (e w) S G ∧
    (∀ n ν, Rd_entry_d (M := D) n ν G →
      FilterZF.Maximal_d (ℳ := D) (e X) ν ∧ CompleteOn (M := D) (e T) ν ∧
      CompleteOn (M := D) (e L) ν ∧ CompleteOn (M := D) (e P) ν ∧
      ∀ q, J q → CompleteOn (M := D) (e q) ν) ∧
    (∀ x, D.mem x (i (j R)) → ∀ n m ν ρ, Rd_entry_d (M := D) n ν G →
      Rd_entry_d (M := D) m ρ G → Step (M := D) (i Q) x n m → Projects (M := D) ν ρ (e p)) ∧
    ∀ x, D.mem x (i (j R)) → (D.mem x A ↔ ¬ BadBranch (M := D) (e w) (e X) (i Q) (e p) G x)

include hw wd rank carrier

theorem index_cover : Covers (M := N) (j w) rj := by
  obtain ⟨eq,fix⟩ := copy_omega CM order g hw wd rank carrier a
  intro t ht
  have mem := a.i.mem.mpr ht
  rw [eq] at mem
  obtain ⟨n,hn⟩ := checked_cover CM order g a _ mem
  exact ⟨n,a.i.inj ((fix n).trans hn)⟩

set_option maxHeartbeats 1000000 in
/-- In particular A is in the collapse range. No internal UB
hypothesis on any candidate preimage is used here. -/
theorem recover_system {R T : M.Domain} {A : D.Domain}
    (sub : D.MemberSubset A (i (j R))) (src : Source CM order g a w R T A) :
    ∃ B, i B = A ∧ N.MemberSubset B (j R) ∧ Represents (M := N) (j w) (j R) B (j T) := by
  obtain ⟨X,p,Q,S,G,L,fp,labels,pow,fg,good,proj,test⟩ := src
  obtain ⟨_,fq⟩ := labels.1
  have pick (n : ι) := fg.2.1 _ (a.e.mem.mpr n.property)
  let ν n := Classical.choose (pick n)
  have row n : Rd_entry_d (M := D) (e n.val) (ν n) G := (Classical.choose_spec (pick n)).2
  have data n := good _ _ (row n)
  have ultra n := (data n).1
  have find n := old_trace Z CM O g a.e a.ground pow (ultra n) (data n).2.2.1
  let μ n := Classical.choose (find n)
  have tr n : OldTrace a.e X (μ n) (ν n) := Classical.choose_spec (find n)
  have coded : Coded (M := D) (e w) re ν := ⟨S,G,fg,row⟩
  have cover := checked_cover CM order g (w := w) a
  have cover' := index_cover CM order g hw wd rank carrier a
  obtain ⟨⟨H,bound⟩,old⟩ := trace_list Z ZD a.e cover coded tr
  obtain ⟨K,F,ff,rows⟩ := lift_list CM order g hw wd rank carrier a old bound
  have el : Elementary j := countable_elementary CM order g hw rank carrier a
  obtain ⟨_,fix⟩ := copy_omega CM order g hw wd rank carrier a
  have step x (n m : ι) :
      Step (M := N) Q x (j n.val) (j m.val) ↔ Step (M := D) (i Q) (i x) (e n.val) (e m.val) := by
    rw [← fix n,← fix m]
    exact map_step a.i fq
  have coherent x (hx : N.mem x (j R)) (n m : ι) (h : Step (M := N) Q x (j n.val) (j m.val)) :=
    proj _ (a.i.mem.mpr hx) _ _ _ _ (row n) (row m) ((step x n m).mp h)
  let W := j w
  let Y := j X
  let P' := j p
  let R' := j R
  let zN := ZN
  obtainₛ B,hb := ⟪x ∈ R' | ¬ BadBranch(W,Y,Q,P',F,x)⟫
  have bx : N.MemberSubset B (j R) := fun x hx => ((hb x).mp hx).1
  have compare x (hx : N.mem x (j R)) :
      BadBranch (M := D) (e w) (e X) (i Q) (e p) G (i x) ↔
        BadBranch (M := N) W Y Q P' F x := by
    rw [branch_iff cover fg row,branch_iff cover' ff rows]
    have edges : (fun n m : ι => Step (M := D) (i Q) (i x) (e n.val) (e m.val)) =
        (fun n m : ι => Step (M := N) Q x (j n.val) (j m.val)) :=
      funext fun n => funext fun m => propext (step x n m).symm
    rw [edges]
    let rel := fun n m : ι => Step (M := N) Q x (j n.val) (j m.val)
    have ps : ∀ n m, rel n m → Fn0_d (M := M) X X p := fun _ _ _ => fp
    exact ⟨descent_up CM order g hw wd rank carrier a (p := fun _ _ => p) ultra tr ps coded
        (fun n => (data n).2.2.2.1) (coherent x hx),
      descent_down CM order g hw wd rank carrier a (p := fun _ _ => p) ultra tr ps
        (fun n => (data n).2.2.2.2)⟩
  have same x (hx : N.mem x (j R)) : D.mem (i x) A ↔ N.mem x B :=
    (test _ (a.i.mem.mpr hx)).trans ((not_congr (compare x hx)).trans
      ((hb x).trans (and_iff_right hx)).symm)
  refine ⟨B,?_,bx,Y,Q,P',K,F,labels,lift_fn Z ZN j el fp,ff,?_,?_,
    fun x hx => (hb x).trans (and_iff_right hx)⟩
  · apply ZD.1.eq_of_same_members
    intro y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := (a.i.full B y).mp hy
      exact (same x (bx x hx)).mpr hx
    · intro hy
      obtain ⟨x,hx,rfl⟩ := (a.i.full _ y).mp (sub y hy)
      exact a.i.mem.mpr ((same x hx).mp hy)
  · intro k b kb
    obtain ⟨n,rfl⟩ := cover' k (ff.bound_l kb).1
    rw [unique_edge ff kb (rows n)]
    exact push_good Z ZN j el (OldTrace.maximal Z a.e ZD (tr n) (ultra n))
      (OldTrace.complete Z a.e ZD (tr n) (ultra n) (data n).2.1)
  · intro x hx k l b c kb lc h
    obtain ⟨n,rfl⟩ := cover' k (ff.bound_l kb).1
    obtain ⟨m,rfl⟩ := cover' l (ff.bound_l lc).1
    rw [unique_edge ff kb (rows n),unique_edge ff lc (rows m)]
    exact push_proj Z ZN j el (trace_projects Z a.e (tr n) (tr m) (ultra m) fp (coherent x hx n m h))

end UltimateL.Sealing.Measure
