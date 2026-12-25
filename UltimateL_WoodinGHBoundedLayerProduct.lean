import YesMetaZFC.SetTheory.Ord.Arithmetic.Identity
import UltimateL_WoodinGHBoundedLayerInitial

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

include Z in
theorem gh_layer_add_upper (od : M.IsOrdinal d) (oi : M.IsOrdinal i) (ad : M.mem a d)
    (left : M.IsOrdinalAddition J h a i) (right : M.IsOrdinalAddition J k d i) :
    h = k ∨ M.mem h k := by
  have oa := od.mem ad
  obtain ⟨b,ab,_⟩ := ZF.ordinalAddition_existsUnique_rightRemainder Z J oa od ad
  have ob := ab.right_isOrdinal
  obtain ⟨c,bi,_⟩ := ZF.ordinalAddition_existsUnique Z J b oi
  have oc := ZF.ordinalAddition_isOrdinal Z J ob oi bi
  obtain ⟨v,ac,_⟩ := ZF.ordinalAddition_existsUnique Z J a oc
  have vk := ZF.ordinalAddition_assoc Z J oa ob oi ab bi ac right
  subst v
  rcases ZF.ordinalAddition_right_eq_or_mem Z J ob oi bi with rfl|ic
  · obtain ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique Z J a oi
    exact .inl ((uniq _ left).trans (uniq _ ac).symm)
  · exact .inr ((ZF.ordinalAddition_values_mem_iff Z J oa oi oc left ac).mpr ic)

variable (hw : M.IsOmega w) (wk : M.mem w κ) (card : M.IsCardinal J κ)
    (prod : M.IsOrdinalMultiplication J β κ w)

include Z hw wk card prod in
theorem gh_layer_product_limit : M.IsLimitOrdinal β ∧ M.mem w β := by
  have ow := hw.isOrdinal K
  have lw := hw.isLimitOrdinal K
  have ok := card.1
  have ob := ZF.ordinalMultiplication_isOrdinal Z J ok ow prod
  have up {i : M.Domain} (ib : M.mem i β) : ∃ j, M.mem j β ∧ M.mem i j := by
    obtain ⟨V,read,u⟩ := (ZF.ordinalMultiplication_limit_iff Z J ok lw).mp prod
    obtain ⟨v,vV,iv⟩ := (u i).mp ib
    obtain ⟨n,nw,mul⟩ := (read v).mp vV
    exact ⟨v,ZF.ordinalMultiplication_isIncreasingOnOrdinals Z J ok ⟨w,wk⟩
      n w (ow.mem nw) ow nw v β mul prod,iv⟩
  obtain ⟨e,ew,first⟩ := KP.mem_minimal_exists_d K lw.2.1
  have zero : ∀ u, ¬ M.mem u e := fun u ue => first u (ow.transitive e ew u ue) ue
  have ee := (ZF.ordinalMultiplication_zero_iff Z J ok zero).mpr zero
  obtain ⟨v,ve,_⟩ := ZF.ordinalAddition_existsUnique Z J e ow
  have vw := ZF.ordinalAddition_empty_left Z J zero w ow v ve
  subst v
  have wb : M.mem w β := (ZF.ordinalMultiplication_mem_iff Z J ok ow prod).mpr
    ⟨e,ew,e,ee,w,wk,ve⟩
  exact ⟨⟨ob,⟨w,wb⟩,fun _ => up⟩,wb⟩

include Z hw card prod in
theorem gh_layer_product_add (ab : M.mem a β) (ib : M.mem i β)
    (add : M.IsOrdinalAddition J h a i) : M.mem h β := by
  have ow := hw.isOrdinal K
  have ok := card.1
  have ob := ZF.ordinalMultiplication_isOrdinal Z J ok ow prod
  obtain ⟨V,read,u⟩ := (ZF.ordinalMultiplication_limit_iff Z J ok (hw.isLimitOrdinal K)).mp prod
  obtain ⟨b,bV,ab'⟩ := (u a).mp ab
  obtain ⟨m,mw,bm⟩ := (read b).mp bV
  obtain ⟨n,nw,c,cn,r,rk,ci⟩ := (ZF.ordinalMultiplication_mem_iff Z J ok ow prod).mp ib
  have om := ow.mem mw
  have on' := ow.mem nw
  have bo := ZF.ordinalMultiplication_isOrdinal Z J ok om bm
  have co := ZF.ordinalMultiplication_isOrdinal Z J ok on' cn
  obtain ⟨l,mn,_⟩ := ZF.ordinalAddition_existsUnique Z J m on'
  have lw := ZF.ordinalAddition_mem_omega Z J hw mw nw mn
  obtain ⟨d,dl,_⟩ := ZF.ordinalMultiplication_existsUnique Z J κ (ow.mem lw)
  obtain ⟨v,bc,_⟩ := ZF.ordinalAddition_existsUnique Z J b co
  have dv := ZF.ordinalMultiplication_add Z J ok om on' mn dl bm cn bc
  subst v
  obtain ⟨p,dr,_⟩ := ZF.ordinalAddition_existsUnique Z J d (ok.mem rk)
  have pb := (ZF.ordinalMultiplication_mem_iff Z J ok ow prod).mpr ⟨l,lw,d,dl,r,rk,dr⟩
  obtain ⟨q,bi,_⟩ := ZF.ordinalAddition_existsUnique Z J b (ob.mem ib)
  have qp := ZF.ordinalAddition_assoc Z J bo co (ok.mem rk) bc ci bi dr
  subst q
  rcases gh_layer_add_upper Z bo (ob.mem ib) ab' add bi with eq|lt
  · exact eq.symm ▸ pb
  · exact ob.transitive _ pb _ lt

include Z hw wk card prod in
theorem gh_layer_product_arithmetic : GhLayerArithmetic Z w β := by
  refine ⟨fun _ _ _ => gh_layer_product_add Z hw card prod,?_⟩
  intro i h ib mul
  have ow := hw.isOrdinal K
  have ob := ZF.ordinalMultiplication_isOrdinal Z J card.1 ow prod
  obtain ⟨z,mz,_⟩ := ZF.ordinalMultiplication_existsUnique Z J w ob
  have zb := ZF.ordinalMultiplication_assoc Z J ow card.1 ow
    (gh_layer_omega_initial Z hw wk card) prod mz prod
  subst z
  exact ZF.ordinalMultiplication_isIncreasingOnOrdinals Z J ow (hw.isLimitOrdinal K).2.1
    i β (ob.mem ib) ob ib h β mul mz

include Z hw wk card prod in
theorem gh_layer_ready_at_initial_omega (real : Baire_d J w R) (ar : M.MemberSubset A R)
    (seed : Seed (M:=M) A R S) (lev : Ja_d (M:=M) S β U) :
    ∃ su : M.mem S U, GhReadyAt (M:=M) S U su := by
  obtain ⟨lim,wb⟩ := gh_layer_product_limit Z hw wk card prod
  exact gh_layer_ready_of_arithmetic Z real ar seed lim wb
    (gh_layer_product_arithmetic Z hw wk card prod) lev

#print axioms gh_layer_add_upper
#print axioms gh_layer_product_limit
#print axioms gh_layer_product_add
#print axioms gh_layer_product_arithmetic
#check gh_layer_ready_at_initial_omega
#print axioms gh_layer_ready_at_initial_omega
end UltimateL.Intro.RankMarker
