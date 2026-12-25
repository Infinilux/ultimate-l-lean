import UltimateL_WoodinGHBoundedLayerGraph

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


variable {ν ρ θ δ : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J)
    (lim : M.IsLimitOrdinal j) (wj : M.mem w j)
    (tr : M.TransitiveSet S) (lev : Ja_d S j L) (rl : M.mem R L)
    (check : GhLayerIndex (M:=M) w R L P η H) (rw : RankedWadge (D:=M) w R Q ν W)

include Z real ad lim wj tr lev rl check rw in
set_option maxHeartbeats 1300000 in
/-- The index in the collapsed certificate is exactly the ambient rank,
not just an embedding into the Wadge order. -/
theorem gh_layer_ambient_rank (bp : M.mem B P) (ie : M.mem i η)
    (bi : Rd_entry_d B i H) (bs : Rd_entry_d B ρ W) : i = ρ := by
  have r := gh_layer_index_sound Z real check
  have s : GhLayerRank (M:=M) w R Q Q ν W := by
    refine ⟨fun Y => ⟨fun yq => ⟨yq,(rw.1 _).mp yq⟩,And.left⟩,
      rw.2.1,rw.2.2.1.2.1,rw.2.2.2.1,?_⟩
    intro A B i h ap bq _ _ ai bh
    exact rw.2.2.2.2 A ap B bq i (rw.2.2.1.bound_l ai).2 h (rw.2.2.1.bound_l bh).2 ai bh
  have sub : M.MemberSubset P Q := fun Y yp => (rw.1 Y).mpr ((r.1 Y).mp yp).2
  have sn := (rw.2.2.1.bound_l bs).2
  rcases KP.ordinal_trichotomy_l K (r.2.1.mem ie) (s.2.1.mem sn) with eq|lt|gt
  · exact eq
  · obtainₛ D,bad := ⟪a ∈ η | ∃ A ∈ P, ∃ b ∈ ν,
      rd_entry0_sat_l(A,a,H) ∧ rd_entry0_sat_l(A,b,W) ∧ a ∈ b⟫
    obtain ⟨a,aa,first⟩ := KP.mem_minimal_exists_d K ⟨i,(bad i).mpr ⟨ie,B,bp,ρ,sn,bi,bs,lt⟩⟩
    obtain ⟨ae,A,ap,b,bn,ha,wa,ab⟩ := (bad a).mp aa
    have an := s.2.1.transitive b bn a ab
    obtain ⟨C,cq,wc⟩ := s.2.2.2.1 a an
    have ca := (s.2.2.2.2 C A a b cq (sub _ ap) an bn wc wa).mpr ab
    have cp : M.mem C P := by
      apply (r.1 _).mpr
      have cr := (rw.1 C).mp cq
      obtain ⟨al,ar⟩ := (r.1 A).mp ap
      exact ⟨Classical.byContradiction fun out =>
        (gh_layer_separates Z real ad lim wj tr lev rl ar al cr out).2 ca.1,cr⟩
    obtain ⟨k,ke,hc⟩ := r.2.2.1 C cp
    have ka := (r.2.2.2.2 C A k a cp ap ke ae hc ha).mp ca
    exact (first k ((bad k).mpr ⟨ke,C,cp,a,an,hc,wc,ka⟩) ka).elim
  · exact (gh_layer_rank_compare Z r s sub bp ie sn bi bs gt).elim

include Z real ad lim wj tr lev rl check rw in
set_option maxHeartbeats 1100000 in
theorem gh_layer_ambient_cut (bs : Rd_entry_d B ρ W) : M.mem B L ↔ M.mem ρ η := by
  have r := gh_layer_index_sound Z real check
  obtain ⟨bq,sn⟩ := rw.2.2.1.bound_l bs
  have br := (rw.1 _).mp bq
  constructor
  · intro bl
    have bp := (r.1 _).mpr ⟨bl,br⟩
    obtain ⟨i,ie,bi⟩ := r.2.2.1 B bp
    exact gh_layer_ambient_rank Z real ad lim wj tr lev rl check rw bp ie bi bs ▸ ie
  · intro se
    obtain ⟨A,ap,ha⟩ := r.2.2.2.1 ρ se
    obtain ⟨al,ar⟩ := (r.1 A).mp ap
    have aq := (rw.1 _).mpr ar
    obtain ⟨i,iv,ai⟩ := rw.2.2.1.2.1 A aq
    have eq := gh_layer_ambient_rank Z real ad lim wj tr lev rl check rw ap se ha ai
    apply Classical.byContradiction
    intro miss
    have lt := gh_layer_separates Z real ad lim wj tr lev rl ar al br miss
    have is' := (rw.2.2.2.2 A aq B bq i iv ρ sn ai bs).mp lt
    exact KP.mem_irrefl_d K ρ (eq.symm ▸ is')

#print axioms gh_layer_ambient_rank
#print axioms gh_layer_ambient_cut
end UltimateL.Intro.RankMarker
