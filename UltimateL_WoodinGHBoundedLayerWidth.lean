import UltimateL_WoodinGHBoundedLayerPresentedGraph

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


variable {δ γ ρ ν j' : M.Domain}

include Z in
set_option maxHeartbeats 1300000 in
/-- The collapsed interval cannot be longer than the original ordinal
interval. The domain of the collapse need not be transitive or closed
under any of the addition operations. -/
theorem gh_layer_collapse_width (tt : M.TransitiveSet T) (iso : Mc_iso_d H T C)
    (oi : M.IsOrdinal i)
    (ze : Rd_entry_d ζ η C) (jj : Rd_entry_d j j' C)
    (add : M.IsOrdinalAddition J j ζ i) (sum : M.IsOrdinalAddition J t η i) :
    ¬ M.mem t j' := by
  intro tj
  have jt := (iso.function.bound_l jj).2
  have ne : ¬ M.mem t η := by
    intro te
    have te' : M.mem t t := (ZF.ordinalAddition_mem_iff Z J oi sum).mpr (.inl te)
    exact KP.mem_irrefl_d K _ te'
  obtain ⟨u,ut⟩ := iso.onto t (tt _ jt _ tj)
  rcases (ZF.ordinalAddition_mem_iff Z J oi add).mp ((iso.member _ _ _ _ ut jj).mpr tj)
      with uz|⟨n,ni,zn⟩
  · exact ne ((iso.member _ _ _ _ ut ze).mp uz)
  obtain ⟨s,en,_⟩ := ZF.ordinalAddition_existsUnique Z J η (oi.mem ni)
  have st : M.mem s t := (ZF.ordinalAddition_mem_iff Z J oi sum).mpr (.inr ⟨n,ni,en⟩)
  obtainₛ B,bad := ⟪a ∈ i | ∃ x y z, Formula.satisfies_isOrdinalAddition_iff(x,ζ,a) ∧
    Formula.satisfies_isOrdinalAddition_iff(y,η,a) ∧ rd_entry0_sat_l(x,z,C) ∧ y ∈ z⟫ using J
  obtain ⟨a,ab,first⟩ := KP.mem_minimal_exists_d K ⟨n,(bad n).mpr ⟨ni,u,s,t,zn,en,ut,st⟩⟩
  obtain ⟨ai,x,y,z,xa,ya,xz,yz⟩ := (bad a).mp ab
  obtain ⟨v,vy⟩ := iso.onto y (tt _ (iso.function.bound_l xz).2 _ yz)
  rcases (ZF.ordinalAddition_mem_iff Z J (oi.mem ai) xa).mp
    ((iso.member _ _ _ _ vy xz).mpr yz) with vz|⟨b,ba,zb⟩
  · have ye := (iso.member _ _ _ _ vy ze).mp vz
    exact KP.mem_irrefl_d K y ((ZF.ordinalAddition_mem_iff Z J (oi.mem ai) ya).mpr (.inl ye))
  have bi := oi.transitive _ ai _ ba
  obtain ⟨r,eb,_⟩ := ZF.ordinalAddition_existsUnique Z J η (oi.mem bi)
  exact first b ((bad b).mpr ⟨bi,v,r,y,zb,eb,vy,
    (ZF.ordinalAddition_mem_iff Z J (oi.mem ai) ya).mpr (.inr ⟨b,ba,eb⟩)⟩) ba

include Z in
set_option maxHeartbeats 1300000 in
theorem gh_layer_collapse_two_blocks (hw : M.IsOmega w) (tt : M.TransitiveSet T)
    (iso : Mc_iso_d H T C) (oz : M.IsOrdinal ζ) (oe : M.IsOrdinal η)
    (oj : M.IsOrdinal j') (ze : Rd_entry_d ζ η C) (jj : Rd_entry_d j j' C)
    (one : M.IsOrdinalAddition J h ζ w) (two : M.IsOrdinalAddition J j h w)
    (wd : M.mem w δ) (lim : M.IsLimitCardinal J δ) (ed : M.mem η δ) :
    M.mem j' δ := by
  have ow := hw.isOrdinal K
  obtain ⟨κ,kd,ck,wk,ek⟩ : ∃ κ, M.mem κ δ ∧ M.IsCardinal J κ ∧ M.mem w κ ∧ M.mem η κ := by
    rcases KP.ordinal_trichotomy_l K ow oe with eq|lt|gt
    · obtain ⟨k,kd,kc,jk⟩ := lim.2 _ wd
      exact ⟨k,kd,kc,jk,eq ▸ jk⟩
    · obtain ⟨k,kd,kc,ek⟩ := lim.2 _ ed
      exact ⟨k,kd,kc,kc.1.transitive _ ek _ lt,ek⟩
    · obtain ⟨k,kd,kc,jk⟩ := lim.2 _ wd
      exact ⟨k,kd,kc,jk,kc.1.transitive _ jk _ gt⟩
  obtain ⟨b,bm,_⟩ := ZF.ordinalMultiplication_existsUnique Z J κ ow
  have bd := gh_layer_product_small Z hw wd lim.1 kd wd bm
  have kb := gh_layer_first_block Z hw wk ck.1 bm
  have ob := lim.1.1.mem bd
  have wb := ob.transitive _ kb _ wk
  obtain ⟨l,plus,_⟩ := ZF.ordinalAddition_existsUnique Z J w ow
  have lb := gh_layer_product_add Z hw ck bm wb wb plus
  have ol := ob.mem lb
  obtain ⟨u,zu,_⟩ := ZF.ordinalAddition_existsUnique Z J ζ ol
  obtain ⟨t,et,_⟩ := ZF.ordinalAddition_existsUnique Z J η ol
  have eq := ZF.ordinalAddition_assoc Z J oz ow ow one plus zu two
  subst u
  have tb := gh_layer_product_add Z hw ck bm (ob.transitive _ kb _ ek) lb et
  have td := lim.1.1.transitive _ bd _ tb
  rcases KP.ordinal_trichotomy_l K oj (ob.mem tb) with eq|lt|gt
  · exact eq.symm ▸ td
  · exact lim.1.1.transitive _ td _ lt
  · exact (gh_layer_collapse_width Z tt iso ol ze jj zu et gt).elim

#print axioms gh_layer_collapse_width
#print axioms gh_layer_collapse_two_blocks
end UltimateL.Intro.RankMarker
