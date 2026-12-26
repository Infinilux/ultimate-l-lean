import UltimateL_WoodinGHLarsonClosedCollapseSize
import UltimateL_WoodinGHLarsonCanonicalCollapseBijection
import YesMetaZFC.Model.Forcing.Collapse.Iteration
import YesMetaZFC.Model.Forcing.Distributive.NoNewReals

/-! The original countably closed CH forcing, with the genuine
conditions exposed and the resulting bijection recoverable from its
actual generic filter. No externally countable ground is needed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhLarsonClosedCH (w A Ω B L : M.Domain) : Prop where
  omega : M.IsOmega w
  power : M.IsPowerSetOf A w
  first : M.IsHartogsNumber J Ω w
  conditions : ∀ p, M.mem p B ↔ Coll_d J w Ω A p
  orderGraph : ∀ p q, Entry_d M p q L ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p
  order : Cond_order_d M B L B
  closed : Closed_d J B L B w
  size : M.CardinalLessOrEqual J B A

include C in
/-- The actual countable partial maps Ω ⇀ P(ω) are the conditions,
ordered by reverse graph inclusion, and inject into the old P(ω). -/
theorem gh_larson_closed_ch_setup {w A Ω : M.Domain}
    (hw : M.IsOmega w) (power : M.IsPowerSetOf A w) (first : M.IsHartogsNumber J Ω w) :
    ∃ B L, GhLarsonClosedCH C w A Ω B L := by
  obtain ⟨B,L,cb,rl,ord,close⟩ := collapse_closed_l M C hw Ω A
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct Z J Ω A
  have hsize := gh_larson_closed_ch_conditions_small C hw power first prod (B:=B) (by
    intro p pb
    have hp := (cb p).mp pb
    refine ⟨?_,hp.2.2⟩
    intro t tp
    obtain ⟨i,a,it⟩ := hp.1.1 t tp
    obtain ⟨iΩ,aA⟩ := hp.2.1 i a ⟨t,it,tp⟩
    exact (prod t).mpr ⟨i,iΩ,a,aA,it⟩)
  exact ⟨B,L,hw,power,first,cb,rl,ord,close,hsize⟩

variable (hE : Extensional M) (k : Bool) in
private set_predicate GhLarsonClosedPick / ghLarsonClosedPick_m (a p) in M using hE :=
  ⟪∃ c, if k then entry_sat_l(a,c,p) else entry_sat_l(c,a,p)⟫

private theorem larson_closed_pick {Z₁ : M.Models ZF} {B L : M.Domain} {G : M.Domain → Prop}
    (g : Generic_d M B L B G) (k : Bool) (a : M.Domain)
    (dense : ∀ p₀, G p₀ → Dense_d M B L B
      (fun p => ∃ c, if k then Entry_d M a c p else Entry_d M c a p) p₀) :
    ∃ p, G p ∧ ∃ c, if k then Entry_d M a c p else Entry_d M c a p := by
  obtain ⟨p₀,gp₀⟩ := g.inhabited
  exact generic_pick_l Z₁ g ⟨1,⟨closedₛ ghLarsonClosedPick_m k (.bound 1) .newest⟩,
    ⟨fun _ => a,fun _ => a⟩,fun _ => readₛ ghLarsonClosedPick_sat_l Z₁.1 k _ _ _⟩ gp₀ (dense p₀ gp₀)

section Generic
variable {w A Ω B L : M.Domain} (data : GhLarsonClosedCH C w A Ω B L)
variable {G : M.Domain → Prop} (g : Generic_d M B L B G)
local_alias "E" => extension_l M Z B L B G
local_alias "ZE" => preserves_zf_l data.order Z g
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)

/-- The collapse's real set-function is exactly the union of G.
The last equivalence is retained rather than discarded after totality
and surjectivity, so its graph can be reconstructed from G. -/
theorem gh_larson_closed_ch_union {b : M.Domain}
    (gb : G b) (e : FullMap M E)
    (eval : ∀ x t, Check_d M b x t → Qval_d M B L B G t (e.map x)) :
    ∃ F : E.Domain, E.IsSetFunctionFromTo JE F (e.map Ω) (e.map A) ∧
      E.IsSetSurjectiveOnto JE F (e.map Ω) (e.map A) ∧
      ∀ x a, Entry_d E x a F ↔ ∃ p, G p ∧
        ∃ i y, Entry_d M i y p ∧ e.map i = x ∧ e.map y = a := by
  classical
  obtain ⟨o,empty,_⟩ := data.omega.1.1
  have oA := (data.power o).mpr (fun i io => (empty i io).elim)
  have typed {p} (gp : G p) := (data.conditions p).mp (g.proper p gp).1
  have ext {p i a} (pb : M.mem p B) (iΩ : M.mem i Ω) (aA : M.mem a A)
      (unused : ¬ ∃ x, M.PairMember J i x p) :
      ∃ q, Below_d M B L B q p ∧ Entry_d M i a q := by
    obtain ⟨q,qc,pq,edge⟩ := coll_extend_l J Z data.omega ((data.conditions p).mp pb) iΩ aA unused
    have qb := (data.conditions q).mpr qc
    refine ⟨q,⟨qb,fun e => KP.mem_irrefl_d K B (e ▸ qb),?_⟩,edge⟩
    exact (data.orderGraph q p).mpr ⟨qb,pb,pq⟩
  have rows i (iΩ : M.mem i Ω) : ∃ p, G p ∧ ∃ a, Entry_d M i a p := by
    refine larson_closed_pick (Z₁:=Z) g true i fun _ _ p hp => ?_
    by_cases used : ∃ a, Entry_d M i a p
    · exact ⟨p,below_refl_l data.order hp.1 hp.2.1,used⟩
    · obtain ⟨q,qp,ia⟩ := ext hp.1 iΩ oA used
      exact ⟨q,qp,o,ia⟩
  have cols a (aA : M.mem a A) : ∃ p, G p ∧ ∃ i, Entry_d M i a p := by
    refine larson_closed_pick (Z₁:=Z) g false a fun _ _ p hp => ?_
    obtain ⟨i,iΩ,unused⟩ := coll_fresh_l J Z ((data.conditions p).mp hp.1)
      (data.first.not_cardinalLessOrEqual K)
    obtain ⟨q,qp,ia⟩ := ext hp.1 iΩ aA unused
    exact ⟨q,qp,i,ia⟩
  obtain ⟨F,ff,read⟩ := generic_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE))
    data.order Z g gb (fun gp => ⟨(typed gp).1,(typed gp).2.1⟩)
    (fun p q edge => ((data.orderGraph p q).mp edge).2.2) rows e.map e.inj e.full eval
  refine ⟨F,ff,?_,read⟩
  intro a aa
  obtain ⟨y,yA,rfl⟩ := (e.full A a).mp aa
  obtain ⟨p,gp,i,iy⟩ := cols y yA
  exact ⟨e.map i,e.mem.mpr ((typed gp).2.1 i y iy).1,
    (read (e.map i) (e.map y)).mpr ⟨p,gp,i,y,iy,rfl,rfl⟩⟩

set_option maxHeartbeats 1700000 in
/-- Any actual generic extension has CH, the same subsets of ω, and a
canonical bijection f from its genuine ω₁ onto that same powerset.
The concrete rebuilding law is: take the generic union F, then
enumerate its values by their first appearance in the ordinal Ω. -/
theorem gh_larson_closed_ch_generic :
    ∃ b, ∃ e : FullMap M E, ∃ F S r f : E.Domain,
      G b ∧ (∀ x t, Check_d M b x t → Qval_d M B L B G t (e.map x)) ∧
      E.IsOmega (e.map w) ∧ E.IsPowerSetOf (e.map A) (e.map w) ∧
      E.IsHartogsNumber JE (e.map Ω) (e.map w) ∧ CH_d JE ∧
      E.IsSetFunctionFromTo JE F (e.map Ω) (e.map A) ∧
      E.IsSetSurjectiveOnto JE F (e.map Ω) (e.map A) ∧
      (∀ x a, Entry_d E x a F ↔ ∃ p, G p ∧
        ∃ i y, Entry_d M i y p ∧ e.map i = x ∧ e.map y = a) ∧
      (∀ i, E.mem i S ↔ E.mem i (e.map Ω) ∧ GhLarsonFirstAppearance F i) ∧
      Or_subset_rank_d JE S (e.map Ω) r ∧ E.IsSetBijectionFromTo JE f (e.map Ω) (e.map A) ∧
      ∀ i a, Entry_d E i a f ↔ ∃ j, Entry_d E j i r ∧ Entry_d E j a F := by
  obtain ⟨b,gb⟩ := g.inhabited
  obtain ⟨map,eval,full,inj⟩ := check_map_l data.order Z g gb
  let e : FullMap M E := ⟨map,inj,full⟩
  have wE := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) data.omega
  have ΩE := image_ordinal_l e.map e.inj e.full Z.1 (internal_foundation_l data.order Z g) data.first.1
  have dis := closed_distributive_l data.order Z (ZFC.dc_l J C data.omega) data.omega data.closed
  have power : E.IsPowerSetOf (e.map A) (e.map w) := by
    intro X
    constructor
    · intro hx y yx
      obtain ⟨x,xA,rfl⟩ := (e.full A X).mp hx
      obtain ⟨a,ax,rfl⟩ := (e.full x y).mp yx
      exact e.mem.mpr ((data.power x).mp xA a ax)
    · intro hx
      obtain ⟨t,_,value⟩ := value_name_l X
      obtain ⟨wName,wCheck,_,_⟩ := zf_check_l M Z (g.proper b gb).1 w
      obtain ⟨a,s,aw,as',sx⟩ := no_new_reals_l data.order Z g dis gb wCheck (eval w wName wCheck) value hx
      exact (e.full A X).mpr ⟨a,(data.power a).mpr aw,qval_unique_l (eval a s as') sx⟩
  obtain ⟨F,ff,fo,read⟩ := gh_larson_closed_ch_union C data g gb e eval
  have CE := preserves_zfc_l data.order C g
  have up := ZFC.surjection_bound_l JE CE ff fo
  have cantor := ZF.cardinalLess_powerSet ZE JE power
  have no : ¬ E.CardinalLessOrEqual JE (e.map Ω) (e.map w) := by
    rintro ⟨k,kk⟩
    obtain ⟨h,hh⟩ := up
    exact cantor.2 (ZF.equinumerous_of_cardinalLessOrEqual ZE JE cantor.1
      (ZF.exists_compositionInjection ZE JE hh kk))
  have below x (hx : E.mem x (e.map Ω)) : E.CardinalLessOrEqual JE x (e.map w) := by
    obtain ⟨a,aΩ,rfl⟩ := (e.full Ω x).mp hx
    obtain ⟨h,hh⟩ := (data.first.2 a (data.first.1.mem aΩ)).mp aΩ
    exact ⟨e.map h,image_injection_l e.map e.inj e.full hh⟩
  have first : E.IsHartogsNumber JE (e.map Ω) (e.map w) := ZF.hartogs_bound_l JE ZE ΩE below no
  have ch : CH_d JE := ⟨e.map w,e.map A,e.map Ω,wE,power,first,up⟩
  have lower : E.CardinalLessOrEqual JE (e.map Ω) (e.map A) := by
    apply Classical.byContradiction
    intro fail
    exact cantor.2 (ZF.equinumerous_of_cardinalLessOrEqual ZE JE cantor.1
      (gh_larson_ground_bound_of_no_hartogs CE first fail))
  obtain ⟨S,r,f,appear,rk,fb,fr⟩ :=
    gh_larson_first_appearance_bijection ZE (first.isCardinal ZE JE) ff fo lower
  exact ⟨b,e,F,S,r,f,gb,eval,wE,power,first,ch,ff,fo,read,appear,rk,fb,fr⟩

end Generic

#print axioms gh_larson_closed_ch_setup
#print axioms gh_larson_closed_ch_union
#print axioms gh_larson_closed_ch_generic
end UltimateL.Intro.RankMarker
