import UltimateL_WoodinGHLocalNameStorage
import UltimateL_WoodinGHNativeJensenReadyBound
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison

/-! On the boundary β = ζ · ω, the actual block starts below
one finite cutoff form an internal finite word. Formation of this
word in the ambient ZF model does not require the smaller Jensen
carrier to execute ordinal multiplication. Its genuine finite-word
space supplies membership of the resulting graph in the carrier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "K₁" => ZF.models_kpi_l Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1400000 in
theorem gh_sliding_block_prefix {S β U w ζ h : M.Domain}
    (hw : M.IsOmega w) (trS : M.TransitiveSet S) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (wz : M.mem w ζ) (zb : M.mem ζ β) (hb : M.mem h β)
    (mul : M.IsOrdinalMultiplication J β ζ w) :
    ∃ n χ L, M.mem n w ∧ M.mem χ β ∧ M.mem h χ ∧
      M.IsOrdinalMultiplication J χ ζ n ∧ M.mem L U ∧
      M.IsSetFunctionFromTo J L n χ ∧
      ∀ k a, Rd_entry_d k a L ↔ M.mem k n ∧ M.IsOrdinalMultiplication J a ζ k := by
  have oz := lev.1.mem zb
  have ow := hw.isOrdinal K
  obtain ⟨z,empty,zw⟩ := hw.1.1
  have zz := oz.transitive w wz z zw
  obtain ⟨k,kw,a,am,i,iz,ha⟩ := (ZF.ordinalMultiplication_mem_iff Z J oz ow mul).mp hb
  obtain ⟨n,suc,nw⟩ := hw.1.2 k kw
  obtain ⟨χ,cm,_⟩ := ZF.ordinalMultiplication_existsUnique Z J ζ (ow.mem nw)
  have χb : M.mem χ β := (ZF.ordinalMultiplication_mem_iff Z J oz ow mul).mpr
    ⟨n,nw,χ,cm,z,zz,(ZF.ordinalAddition_zero_iff Z J empty).mpr rfl⟩
  obtain ⟨a',am',sum⟩ := (ZF.ordinalMultiplication_successor_iff Z J oz (ow.mem kw) suc).mp cm
  obtain ⟨_,_,un⟩ := ZF.ordinalMultiplication_existsUnique Z J ζ (ow.mem kw)
  have aEq := (un a' am').trans (un a am).symm
  have hχ := (ZF.ordinalAddition_mem_iff Z J oz (aEq ▸ sum)).mpr (.inr ⟨i,iz,ha⟩)
  have tr := ja_transitive_l S K₁ trS lev.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tr su ready
  have inside := ja_ordinal_subset_l K₁ trS lev.1 lev.2
  have wU := inside w (lev.1.transitive ζ zb w wz)
  have χU := inside χ χb
  obtain ⟨W,wIn,space⟩ := gh_local_finite_word_space Z hw lim trS lev wU χU
  obtainₛ (point) L,lf,read := ⟪k' ∈ n ↦ v ∈ χ | ordMul(v,ζ,k')⟫ using J
  case value =>
    intro k' kn
    have ok := (ow.mem nw).mem kn
    obtain ⟨b,bm,unique⟩ := ZF.ordinalMultiplication_existsUnique Z J ζ ok
    have bχ := (ZF.ordinalMultiplication_mem_iff Z J oz (ow.mem nw) cm).mpr
      ⟨k',kn,b,bm,z,zz,(ZF.ordinalAddition_zero_iff Z J empty).mpr rfl⟩
    exact ⟨b,bχ,bm,fun c cm' => (unique c cm').symm⟩
  have lW := (space L).mpr ⟨n,nw,lf⟩
  exact ⟨n,χ,L,nw,χb,hχ,cm,tr W wIn L lW,lf,read⟩

#print axioms gh_sliding_block_prefix
end UltimateL.Intro.RankMarker
