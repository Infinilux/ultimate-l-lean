import UltimateL_WoodinOrdinaryPoolCoordinate
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

/-! # The ambient indexed pool in Woodin–Steel 3.5

The ambient model must enumerate the pointwise image of the old complete
pool, not all members of the elementary image of that pool. These image
measures need not be measures in the ambient model. For each strength
demand the actual rank embedding graph supplies all image rows at once.
A numbered ambient word catalog is fixed before picking any real or
further probe. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include C in
/-- The internal image set and the original-to-image bijection are built
from the same embedding graph. No set closure of the target is presumed. -/
theorem pointwise_range_of_graph {X Y j U : M.Domain}
    (emb : M.IsSetInjectionFromTo I j X Y) (sub : M.MemberSubset U X) :
    ∃ V h, M.IsSetBijectionFromTo I h U V ∧
      (∀ a b, Rd_entry_d a b h ↔ M.mem a U ∧ Rd_entry_d a b j) ∧
      (∀ b, M.mem b V ↔ ∃ a, M.mem a U ∧ Rd_entry_d a b j) := by
  obtain ⟨h,r⟩ := ZF.exists_restriction Z I j U
  have fn := r.isSetFunctionFromTo emb.1 sub
  obtain ⟨V,ran⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have law a b : Rd_entry_d a b h ↔ M.mem a U ∧ Rd_entry_d a b j := r.2 a b
  have onto b : M.mem b V ↔ ∃ a, M.mem a U ∧ Rd_entry_d a b j := (ran b).trans (exists_congr fun a => law a b)
  have toV : M.IsSetFunctionFromTo I h U V := ⟨fn.1,fn.2.1,fun a ha => by
    obtain ⟨b,_,ab⟩ := fn.2.2 a ha
    exact ⟨b,(ran b).mpr ⟨a,ab⟩,ab⟩⟩
  refine ⟨V,h,⟨⟨toV,fun a b c ac bc => emb.2 a b c ((law a c).mp ac).2 ((law b c).mp bc).2⟩,?_⟩,law,onto⟩
  intro b bv
  obtain ⟨a,ab⟩ := (ran b).mp bv
  exact ⟨a,((law a b).mp ab).1,ab⟩

variable {N : Structure.{v}} (W : N.Models ZF) (e : FullMap M N)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include C W in
/-- From the countability of the old (U), obtain exactly the ambient
finite-word catalog on the checked pointwise image of (U). The result
carries its single bijection and re-identifies each checked copied row. -/
theorem checked_pointwise_pool_numbered {w X Y j U : M.Domain}
    (hw : M.IsOmega w) (emb : M.IsSetInjectionFromTo I j X Y) (sub : M.MemberSubset U X)
    (small : N.CardinalLessOrEqual J (e.map U) (e.map w)) :
    ∃ V h : M.Domain, M.IsSetBijectionFromTo I h U V ∧
      (∀ b, M.mem b V ↔ ∃ a, M.mem a U ∧ Rd_entry_d a b j) ∧
      N.IsSetBijectionFromTo J (e.map h) (e.map U) (e.map V) ∧
      (∀ a b, Rd_entry_d (e.map a) (e.map b) (e.map h) ↔ M.mem a U ∧ Rd_entry_d a b j) ∧
      ∃ L n, Fseq_space_d J (e.map w) (e.map V) L ∧ N.IsSetInjectionFromTo J n L (e.map w) := by
  obtain ⟨V,h,bi,law,pointwise⟩ := pointwise_range_of_graph C emb sub
  have map := image_injection_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) e.map e.inj e.full bi.1
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1
  have bN : N.IsSetBijectionFromTo J (e.map h) (e.map U) (e.map V) := ⟨map,fun y hy => by
    obtain ⟨b,bv,rfl⟩ := (e.full V y).mp hy
    obtain ⟨a,au,ab⟩ := bi.2 b bv
    exact ⟨e.map a,e.mem.mpr au,(edge a b h).mp ab⟩⟩
  obtain ⟨r,inv⟩ := ZF.exists_inverseBijection W J bN
  obtain ⟨f,into⟩ := small
  have vSmall := ZF.exists_compositionInjection W J inv.1 into
  have wn := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP W) hw
  obtain ⟨L,words,n,index⟩ := ZF.fseq_countable_space_l J W wn vSmall
  exact ⟨V,h,bi,pointwise,bN,fun a b => (edge a b h).symm.trans (law a b),L,n,words,index⟩

variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
variable (e₀ : FullMap M E)

include hi g in
include hi g in
/-- Fix κ and the lower ordinary collapse first. At every remaining
height ν, the rank-reflecting graph produces the correct ambient word
catalog on `j``pool` at the same lower collapse. Individual measures are
still native to the reflecting target; this does not assert that the
copied set is an ambient complete pool or produce the quotient charts. -/
theorem steel_actual_numbered_pointwise_pool
    {Q T η : M.Domain} (hw : M.IsOmega w) (wd : Woodin_d I δ) (ηδ : M.mem η δ)
    (eg : ∀ a, Gval_d M P U P G a (e₀.map a)) :
    ∃ X A κ pool, V_d I δ X ∧ M.mem η κ ∧ M.mem κ δ ∧
      (∀ p s a, KPair_d M p s a → M.mem p X → (M.mem p A ↔ ColumnNode (M:=M) w δ Q T p)) ∧
      CompletePool (M:=M) w κ pool ∧ ∃ s : OrdinaryHCStage (w:=w) (δ:=δ) C e₀,
        M.mem κ s.α ∧ ∀ ν, M.mem ν δ →
          ∃ Y B j W k, Wd_witness_d I w δ X A κ ν Y B j W k ∧
            ∃ V h : M.Domain, M.IsSetBijectionFromTo I h pool V ∧
              (∀ b, M.mem b V ↔ ∃ a, M.mem a pool ∧ Rd_entry_d a b j) ∧
              let L := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))
              s.model.IsSetBijectionFromTo L (s.j.map h) (s.j.map pool) (s.j.map V) ∧
              (∀ a b, Rd_entry_d (s.j.map a) (s.j.map b) (s.j.map h) ↔ M.mem a pool ∧ Rd_entry_d a b j) ∧
              ∃ F n, Fseq_space_d L (s.j.map w) (s.j.map V) F ∧
                s.model.IsSetInjectionFromTo L n F (s.j.map w) := by
  have w₁ := wd
  obtain ⟨v,_,ov,vδ,reg,_,_,_⟩ := w₁
  have wδ : M.mem w δ := ov.eq_l Z.1 hw ▸ vδ
  obtain ⟨X,A,κ,pool,rank,above,below,strong,code,good,s,ks,small⟩ :=
    steel_reflecting_pool_bounded C hi hw wd ηδ g e₀ eg (Q:=Q) (T:=T)
  have ps := (v_transitive_l I rank).memberSubset
    (complete_pool_rank Z hw wδ reg.isLimitOrdinal rank below good)
  refine ⟨X,A,κ,pool,rank,above,below,code,good,s,ks,?_⟩
  intro ν vν
  obtain ⟨Y,B,j,W,k,cert⟩ := strong ν vν
  have copy := cert
  obtain ⟨_,_,_,_,_,emb,_,_,_⟩ := copy
  obtain ⟨_,_,_,_,_,_,inject⟩ := emb
  exact ⟨Y,B,j,W,k,cert,checked_pointwise_pool_numbered C (ZFC.models_zf_l s.zfc) s.j hw inject.1 ps
    (small s (fun _ h => h))⟩

#print axioms pointwise_range_of_graph
#print axioms checked_pointwise_pool_numbered
#print axioms steel_actual_numbered_pointwise_pool
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
