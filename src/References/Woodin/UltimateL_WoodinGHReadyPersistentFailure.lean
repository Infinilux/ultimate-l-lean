import UltimateL_WoodinGHReadyLeastUniform
import UltimateL_WoodinGHPlayChoice

/-! A separation between pointwise capture and a common level below an
uncountable regular cardinal is witnessed by a *single* repeatedly lost
OD real on any specified cofinal family. Thus eventual persistence along
even one such family is sufficient, without full upward absoluteness. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1700000 in
theorem gh_cofinal_root_failure {w R κ S D : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (reg : M.IsRegularCardinal J κ) (wk : M.mem w κ)
    (cof : ∀ a, M.mem a κ → ∃ b, M.mem b D ∧ M.mem b κ ∧ M.mem a b)
    (none : ∀ b, M.mem b D → M.mem b κ → ¬ GhCommonRoot (M := M) R S b) :
    ∃ x, M.mem x R ∧ Od_d x ∧ ∀ a, M.mem a κ →
      ∃ b, M.mem b D ∧ M.mem b κ ∧ M.mem a b ∧ ¬ GhRootAt (M := M) S x b := by
  have ok := reg.isCardinal.1
  obtainₛ O,o := ⟪x ∈ R | Od_d(x)⟫
  have small := gh_od_reals_countable Z real ad dc (D := O)
    (fun x h => ((o x).mp h).1) (fun x h => ((o x).mp h).2)
  obtain ⟨P,p⟩ := gh_real_root_relation Z R κ S
  obtainₛ W,un := ⟪O ∪ κ⟫
  obtainₛ Q,_rel,q := ⟪x,a ∈ W | ∀ b ∈ κ, b ∈ D → a ∈ b → rd_entry0_sat_l(x,b,P)⟫ using J
  apply Classical.byContradiction
  intro no
  have total x (xo : M.mem x O) : ∃ a, M.mem a κ ∧ Rd_entry_d x a Q := by
    obtain ⟨xr,ox⟩ := (o x).mp xo
    apply Classical.byContradiction
    intro miss
    refine no ⟨x,xr,ox,?_⟩
    intro a ak
    apply Classical.byContradiction
    intro high
    refine miss ⟨a,ak,(q x a).mpr ⟨(un x).mpr (.inl xo),(un a).mpr (.inr ak),?_⟩⟩
    intro b bk bd ab
    exact (p x b).mpr ⟨xr,bk,Classical.byContradiction (fun h => high ⟨b,bd,bk,ab,h⟩)⟩
  obtain ⟨F,ff,pick⟩ := gh_play_choice Z ok ⟨w,wk⟩ O total
  obtain ⟨z,zk,bound⟩ := gh_small_assignment_bound Z reg wk small ff
  obtain ⟨b,bd,bk,zb⟩ := cof z zk
  apply none b bd bk
  intro x xr ox
  have xo := (o x).mpr ⟨xr,ox⟩
  obtain ⟨a,_,xa⟩ := ff.2.1 x xo
  have ab := (ok.mem bk).transitive z zb a (bound x a xa)
  exact ((p x b).mp (((q x a).mp (pick x xo a xa)).2.2 b bk bd ab)).2.2

theorem gh_uniform_gap_repeated_loss {w R κ S m u D : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (reg : M.IsRegularCardinal J κ) (wk : M.mem w κ)
    (first : GhLeastAt (M := M) (GhRootsBy (M := M) R S) m)
    (common : GhLeastAt (M := M) (GhCommonRoot (M := M) R S) u)
    (mk : M.mem m κ) (ku : M.MemberSubset κ u)
    (cof : ∀ a, M.mem a κ → ∃ b, M.mem b D ∧ M.mem b κ ∧ M.mem a b) :
    ∃ x c, M.mem x R ∧ Od_d x ∧ (M.mem c m ∨ c = m) ∧
      GhFirstRootAt (M := M) S x c ∧ ∀ a, M.mem a κ →
        ∃ b, M.mem b D ∧ M.mem b κ ∧ M.mem a b ∧ M.mem c b ∧ ¬ GhRootAt (M := M) S x b := by
  have ok := reg.isCardinal.1
  obtain ⟨x,xr,ox,recur⟩ := gh_cofinal_root_failure Z real ad dc reg wk cof
    (fun b _ bk => common.2 b (ku b bk))
  obtain ⟨c,cm,small⟩ := (gh_roots_by_iff_first Z (ok.mem mk)).mp first.1 x xr ox
  have ck := cm.elim (ok.transitive m mk c) (fun e => e.symm ▸ mk)
  refine ⟨x,c,xr,ox,cm,small,?_⟩
  intro a ak
  rcases ok.compare_eq_l Z.1 ak ck with eq|ac|ca
  · obtain ⟨b,bd,bk,cb,miss⟩ := recur c ck
    exact ⟨b,bd,bk,eq.symm ▸ cb,cb,miss⟩
  · obtain ⟨b,bd,bk,cb,miss⟩ := recur c ck
    exact ⟨b,bd,bk,(ok.mem bk).transitive c cb a ac,cb,miss⟩
  obtain ⟨b,bd,bk,ab,miss⟩ := recur a ak
  exact ⟨b,bd,bk,ab,(ok.mem bk).transitive a ab c ca,miss⟩

#print axioms gh_cofinal_root_failure
#print axioms gh_uniform_gap_repeated_loss
end UltimateL.Intro.RankMarker
