import UltimateL_WoodinSTPartialUnion
import UltimateL_WoodinGHUnionPower
import UltimateL_WoodinGHUnionHeight

/-! Test the simultaneous family at the ordinal height ζ of the
SCS union, not at the larger possible supremum δ of widths. Under
nonattainment, any ordinary projection is SCS. A bounded alphabet
for the family at ζ would therefore put ζ strictly below itself. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ δ ζ z I E V W f g U : M.Domain}

theorem gh_st_height_cut (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (sup : GhSTWidthSup Z w R θ δ) (un : GhSCSUniverse Z w R f g U)
    (height : GhUnionHeight (M:=M) U ζ) (card : M.IsCardinal J ζ) :
    M.mem w ζ ∧ M.MemberSubset ζ δ ∧ M.mem ζ θ := by
  have wz := (height w).mpr ⟨gh_union_omega Z real idx ad dc th un,real.1.isOrdinal K⟩
  have zd : M.MemberSubset ζ δ := by
    rcases KP.ordinal_trichotomy_l K card.1 sup.card.1 with eq|lt|gt
    · exact eq ▸ fun _ => id
    · exact sup.card.1.transitive.memberSubset lt
    exact (gh_st_width_above_scs_cut Z real idx ad dc th sup un ((height δ).mp gt).1).elim
  exact ⟨wz,zd,KP.ordinal_mem_transitive_of_subset_l K card.1 sup.card.1 zd th.1.transitive sup.small⟩

def GhSTUnionProduct (w R U ζ : M.Domain) : Prop :=
  ∃ S ξ D μ κ o A B H γ q, M.mem ξ ζ ∧ M.MemberSubset S ξ ∧ M.mem ξ U ∧ M.mem S U ∧
    GhSDegrees S R D ∧ GhSCone (M:=M) R D μ ∧ FilterZF.Maximal_d (ℳ:=M) D μ ∧
    FilterZF.Cc_d w D μ ∧ GhLarsonOmegaTwoProduct Z w S R D μ κ o A B H γ q ∧ M.mem ζ γ

set_option maxHeartbeats 3100000 in
theorem gh_st_height_product (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (det : GhOrdinalDeterminacy Z w R θ)
    (sup : GhSTWidthSup Z w R θ δ) (un : GhSCSUniverse Z w R f g U)
    (height : GhUnionHeight (M:=M) U ζ) (card : M.IsCardinal J ζ)
    (cells : GhSTCells (M:=M) R ζ W) (cmp : GhSTCellOrder Z w R ζ W E)
    (fam : GhSTSimultaneous Z w R ζ z I E V)
    (no : ¬ GhSTWidth Z w R δ) : GhSTUnionProduct Z w R U ζ := by
  obtain ⟨wz,_,zt⟩ := gh_st_height_cut Z real idx ad dc th sup un height card
  have inf : M.IsInfiniteCardinal J w ζ :=
    ⟨card,ZF.exists_inclusionInjection Z J (card.1.transitive.memberSubset wz)⟩
  apply Classical.byContradiction
  intro bad
  have codes : GhSTCodeFamily Z w R θ ζ V E := by
    apply gh_st_simultaneous_join Z th zt fam
    intro r rv X P Q B τ Y raw
    obtain ⟨_,_,_,_,_,_,raw',⟨_,_,bound,_⟩,_,_,_,_,code⟩ := fam.entries r rv
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := gh_st_raw_eq raw raw'
    rcases KP.ordinal_trichotomy_l K code.ordinal card.1 with eq|lt|gt
    · exact eq ▸ (fun _ => id)
    · exact card.1.transitive.memberSubset lt
    obtain ⟨S,ξ,D,μ,κ,o,A,B',H,γ,q,_,lt,sub,deg,cone,ultra,cc,prod,le⟩ := bound
    obtain ⟨xu,ox⟩ := (height ξ).mp lt
    obtain ⟨L,pow⟩ := ZF.exists_powerSet Z ξ
    have lu := gh_union_power Z real idx ad dc th un ox xu pow
    have su := gh_parameter_transitive Z un L lu S ((pow S).mpr sub)
    exact (bad ⟨S,ξ,D,μ,κ,o,A,B',H,γ,q,lt,sub,xu,su,deg,cone,ultra,cc,prod,le ζ gt⟩).elim
  have tree := gh_st_family_projection Z real dc det inf zt codes
  have pres := gh_st_presented_of_unattained Z real ad dc th sup no E ⟨cmp.1,ζ,card.1,tree⟩
  obtain ⟨D,F,part⟩ := gh_st_cell_norm Z cells cmp
  have zu := (gh_st_partial_to_union Z real idx ad dc th un card.1 wz part pres).2.2
  exact KP.mem_irrefl_d K ζ ((height ζ).mpr ⟨zu,card.1⟩)

#print axioms gh_st_height_cut
#print axioms gh_st_height_product
end UltimateL.Intro.RankMarker
