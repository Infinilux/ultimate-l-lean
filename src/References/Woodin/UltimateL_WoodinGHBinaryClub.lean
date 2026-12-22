import UltimateL_WoodinGHCorrectType

/-! # From a two-color theorem on consecutive blocks to all small colors

The key point in ZF is that a color recurs arbitrarily high. Otherwise
the least cutoff of each color is a single internal short sequence.
This avoids a choice of homogeneous sets for the individual colors. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω κ X C μ f : M.Domain}

set_predicate GhAbove / ghAbove_m (a z) in M :=
  ⟪∀ i y, rd_entry0_sat_l(i,y,a) → z ∈ y⟫

set_predicate GhCutoff / ghCutoff_m (X C f i z) in M :=
  ⟪∀ a ∈ X, GhInside(a,C) → GhAbove(a,z) → ¬ rd_entry0_sat_l(a,i,f)⟫

def GhPairPartition (κ X : M.Domain) : Prop :=
  ∀ B, ∃ C, Oc_club_d κ C ∧ ∃ p : Prop, ∀ a b z, M.mem a X → M.mem b X →
    GhInside a C → GhInside b C → M.mem z κ → GhInside a z → GhAbove b z →
      (Rd_entry_d a b B ↔ p)

variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ)
    (rich : ∀ C, Oc_club_d (M := M) κ C → ∃ a, M.mem a X ∧ GhInside a C)

include hw wk reg rich in
theorem gh_cofinal_color (mk : M.mem μ κ) (fn : Fn0_d X μ f) (hc : Oc_club_d κ C) :
    ∃ i, M.mem i μ ∧ ∀ z, M.mem z κ → ∃ a, M.mem a X ∧ GhInside a C ∧
      GhAbove a z ∧ Rd_entry_d a i f := by
  have ord := reg.isCardinal.1
  apply Classical.byContradiction
  intro bad
  have cutoff (i) (hi : M.mem i μ) : ∃ z, M.mem z κ ∧ GhCutoff (M := M) X C f i z := by
    apply Classical.byContradiction
    intro no
    refine bad ⟨i,hi,fun z hz => Classical.byContradiction fun none => no ⟨z,hz,?_⟩⟩
    exact fun a ax ac az ai => none ⟨a,ax,ac,az,ai⟩
  obtainₛ (point) g,gf,read := ⟪i ∈ μ ↦ z ∈ κ | z ∈ κ ∧ GhCutoff(X,C,f,i,z) ∧
    ∀ u ∈ z, ¬ GhCutoff(X,C,f,i,u)⟫ using J
  case total =>
    intro i hi
    obtainₛ B,bs := ⟪z ∈ κ | GhCutoff(X,C,f,i,z)⟫
    obtain ⟨z,hz,h⟩ := cutoff i hi
    obtain ⟨u,ub,first⟩ := KP.mem_minimal_exists_d K ⟨z,(bs z).mpr ⟨hz,h⟩⟩
    obtain ⟨uk,cut⟩ := (bs u).mp ub
    have least v vu h := first v ((bs v).mpr ⟨ord.transitive u uk v vu,h⟩) vu
    exact ⟨u,uk,cut,least⟩
  case unique =>
    rintro _ _ u v ⟨uk,cut,least⟩ ⟨vk,c,l⟩
    rcases ord.compare_eq_l Z.1 uk vk with eq | uv | vu
    · exact eq
    · exact (l u uv cut).elim
    · exact (least v vu c).elim
  obtainₛ R,ran := ⟪ranₛ(g)⟫ via gf
  obtain ⟨β,bk,bound⟩ := (reg.range_bounded_of_domain_mem Z J mk gf ran).exists_bound
  obtain ⟨D,hd,tail⟩ := oc_tail_club_l K reg.isLimitOrdinal bk
  obtain ⟨L,hl,both⟩ := oc_inter_club_l J Z hw wk reg hc hd
  obtain ⟨a,ax,al⟩ := rich L hl
  obtain ⟨i,hi,ai⟩ := fn.2.1 a ax
  obtain ⟨z,_,iz⟩ := gf.2.2 i hi
  refine ((read i z).mp iz).2.2.1 a ax (al.mono fun x hx => ((both x).mp hx).1) ?_ ai
  intro j y jy
  obtain ⟨yk,by'⟩ := (tail y).mp (((both y).mp (al j y jy)).2)
  exact (bound z ((ran z).mpr ⟨i,iz⟩)).elim (fun eq => eq.symm ▸ by')
    (fun lt => (ord.mem yk).transitive β by' z lt)

include hw wk reg rich in
theorem gh_partition_of_pairs
    (bounded : ∀ a, M.mem a X → ∃ z, M.mem z κ ∧ GhInside a z)
    (pair : GhPairPartition (M := M) κ X) : GhPartition (M := M) κ X := by
  intro μ mk f fn
  obtainₛ G,prod := ⟪X × X⟫ using J
  obtainₛ B,h := ⟪p ∈ G | ∃ a ∈ X, ∃ b ∈ X, kpair0_sat_l(p,a,b) ∧
    ∃ i, rd_entry0_sat_l(a,i,f) ∧ rd_entry0_sat_l(b,i,f)⟫
  have eq a b (ax : M.mem a X) (bx : M.mem b X) : Rd_entry_d a b B ↔
      ∃ i, Rd_entry_d a i f ∧ Rd_entry_d b i f := by
    constructor
    · rintro ⟨p,ab,pb⟩
      obtain ⟨_,a',_,b',_,ab',hit⟩ := (h p).mp pb
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ab ab'
      exact hit
    · intro hit
      obtain ⟨p,ab⟩ := J.total a b
      exact ⟨p,ab,(h p).mpr ⟨(prod p).mpr ⟨a,ax,b,bx,ab⟩,a,ax,b,bx,ab,hit⟩⟩
  obtain ⟨C,hc,p,law⟩ := pair B
  obtain ⟨i,hi,above⟩ := gh_cofinal_color Z hw wk reg rich mk fn hc
  have yes : p := by
    obtain ⟨a,ax,ac,_,ai⟩ := above ω wk
    obtain ⟨z,zk,az⟩ := bounded a ax
    obtain ⟨b,bx,bc,bz,bi⟩ := above z zk
    exact (law a b z ax bx ac bc zk az bz).mp ((eq a b ax bx).mpr ⟨i,ai,bi⟩)
  refine ⟨C,i,hc,hi,?_⟩
  intro a ax ac
  obtain ⟨z,zk,az⟩ := bounded a ax
  obtain ⟨b,bx,bc,bz,bi⟩ := above z zk
  obtain ⟨j,aj,bj⟩ := (eq a b ax bx).mp ((law a b z ax bx ac bc zk az bz).mpr yes)
  exact (fn0_function_l K fn).1.2 b j i bj bi ▸ aj

#print axioms gh_cofinal_color
#print axioms gh_partition_of_pairs
end UltimateL.Intro.RankMarker
