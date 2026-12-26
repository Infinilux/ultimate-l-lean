import UltimateL_WoodinClosureReduction
import UltimateL_SteelContinuous
import YesMetaZFC.SetTheory.Descriptive.Projective.Section

/-! # An actual Wilson witness for a real-parameter section query

Pointwise pairing with a fixed real is an internal continuous map,
including at nonstandard finite lengths. A section of a previously
certified pointclass member therefore has a genuine Wilson birth
witness. No uniform tree for existential negation is assumed. -/

namespace UltimateL.Sealing.Reduction
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro
universe u v

section Image
variable {N : Structure.{u}} {E : Structure.{v}} (Z : N.Models ZF) (W : E.Models ZF)
    (e : FullMap N E)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include W in
theorem map_image_on_all_reals {w R h : N.Domain}
    (real : Baire_d I w R) (map : Map (M:=N) w R h) :
    Map (M:=E) (e.map w) (e.map R) (e.map h) := by
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1
  refine ⟨image_fn0_weak_l (ZF.modelsKP Z) W.1 e.map e.inj e.full map.1,?_⟩
  intro x hx y hy xy i hi
  obtain ⟨x₀,xR,rfl⟩ := (e.full R x).mp hx
  obtain ⟨y₀,yR,rfl⟩ := (e.full R y).mp hy
  obtain ⟨i₀,iw,rfl⟩ := (e.full w i).mp hi
  obtain ⟨n,hn,test⟩ := map.2 x₀ xR y₀ yR ((edge _ _ _).mpr xy) i₀ iw
  refine ⟨e.map n,e.mem.mpr hn,?_⟩
  intro z hz v hv zv near a ia
  obtain ⟨z₀,zR,rfl⟩ := (e.full R z).mp hz
  obtain ⟨v₀,vR,rfl⟩ := (e.full R v).mp hv
  have yf := KP.kp_function_from_to_image_l (ZF.modelsKP Z) (ZF.modelsKP W) e.map e.inj e.full
    ((real.2 y₀).mp yR)
  obtain ⟨a₀,_,rfl⟩ := (e.full w a).mp (yf.output_mem_of_pairMember ia)
  apply (edge _ _ _).mp (test z₀ zR v₀ vR ((edge _ _ _).mpr zv) ?_ a₀ ((edge _ _ _).mpr ia))
  intro k hk b kb
  exact (edge _ _ _).mpr (near _ (e.mem.mpr hk) _ ((edge _ _ _).mp kb))

include W in
theorem reduces_image_on_all_reals {w R A B : N.Domain}
    (real : Baire_d I w R) (red : Reduces (M:=N) w R A B) :
    Reduces (M:=E) (e.map w) (e.map R) (e.map A) (e.map B) := by
  obtain ⟨h,map,law⟩ := red
  refine ⟨e.map h,map_image_on_all_reals Z W e real map,?_⟩
  intro x hx y hy rel
  obtain ⟨x₀,xR,rfl⟩ := (e.full R x).mp hx
  obtain ⟨y₀,yR,rfl⟩ := (e.full R y).mp hy
  exact e.mem.trans ((law x₀ xR y₀ yR
    ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1 _ _ _).mpr rel)).trans e.mem.symm)

end Image

section Pair
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem fixed_real_pair_is_continuous {w R J p : M.Domain}
    (real : Baire_d I w R) (digit : Npair_d I w J) (hp : M.mem p R) :
    ∃ h, Map (M:=M) w R h ∧ ∀ x y, Rd_entry_d (M:=M) x y h ↔
      M.mem x R ∧ Rp_d I J p x y := by
  have fp := (real.2 p).mp hp
  obtainₛ (via [rp_unique_l I Z.1]) h, fh, read :=
    ⟪x ∈ R ↦ y ∈ R | Rp_d(J,p,x,y)⟫ using I
  case total =>
    exact fun x hx => (rp_exists_l I Z digit fp ((real.2 x).mp hx)).imp fun y hy => hy.2
  case bound =>
    exact fun x y hx rp => (real.2 y).mpr (rp_type_l I Z digit fp ((real.2 x).mp hx) rp)
  refine ⟨h,⟨fn0_of_function_l _ fh,?_⟩,read⟩
  intro x hx y hy xy i hi
  obtain ⟨n,sn,hn⟩ := real.1.1.2 i hi
  refine ⟨n,hn,?_⟩
  intro z hz v hv zv near a ia
  have ll := ((read x y).mp xy).2
  have rr := ((read z v).mp zv).2
  obtain ⟨l,r,il,ir,code⟩ := (ll.2 i a).mp ia
  exact (rr.2 i a).mpr ⟨l,r,il,near i sn.predecessor_mem r ir,code⟩

theorem fixed_real_section_reduces {w R J p A B : M.Domain}
    (real : Baire_d I w R) (digit : Npair_d I w J)
    (sect : Sect_d I R J B p A) : Reduces (M:=M) w R A B := by
  obtain ⟨h,map,law⟩ := fixed_real_pair_is_continuous Z real digit sect.1
  exact ⟨h,map,fun x hx y _ xy => (sect.2 x y hx ((law x y).mp xy).2).symm⟩
end Pair
end UltimateL.Sealing.Reduction

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Sealing OrdinaryMeasures
universe u
variable (c : Context.{u}) (h : Collapse c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "E" => Collapse.extension c h
local_alias "ZE" => Collapse.zf c h
local_alias "I" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap c.M E) (ge : ∀ a, Gval_d c.M h.P h.U h.P h.H a (e.map a))
variable {R Γ S : E.Domain} (real : Baire_d I (e.map c.w) R) (good : TopGamma (M:=E) (e.map c.w) R Γ)
variable (s : Seed (M:=E) Γ R S)
local_alias "N" => relativeModel ZE S
local_alias "W" => la_model_zf_l S ZE s.transitive
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include ge real good in
/-- If the actual internal answer of a canonical query continuously
reduces to an already UB member of the pointclass, its witness is generated without an
extra hypothesis on the decoded rank or on the external natural numbers. -/
theorem hom_star_of_internal_reducible_query
    {b param o a : N.Domain} (hb : N.mem b (gamma ZE s))
    (out : Output W (s.real ZE) (gamma ZE s) param o a)
    {w₀ : N.Domain} (small : Baire_d J w₀ (s.real ZE))
    (red : Reduction.Reduces (M:=N) w₀ (s.real ZE) a b) :
    HomStarWitness (C:=c.C) (w:=c.w) (δ:=c.δ) (e:=e) a.val := by
  have hin := la_inner_l ZE s.transitive
  let i : FullMap N E := ⟨Subtype.val,hin.inj,hin.full⟩
  have wEq : i.map w₀ = e.map c.w := KP.kp_omega_image_eq_l (ZF.modelsKP W) (ZF.modelsKP ZE)
    i.map i.inj i.full small.1 real.1
  have red' : Reduction.Reduces (M:=E) (e.map c.w) R a.val b.val :=
    wEq ▸ Reduction.reduces_image_on_all_reals W ZE i small red
  have sub : E.MemberSubset a.val R := (image_subset_iff_l i.map i.inj i.full).mpr
    (fun x hx => ((out x).mp hx).1)
  have bmem : E.mem b.val Γ := i.mem.mpr hb
  have ub := Reduction.ub_preimage ZE real ((good b.val).mp bmem).2 red'
  have wd : c.M.mem c.w c.δ := by
    obtain ⟨v,hv,_,vd⟩ := c.sc.1
    exact ((c.omega.eq_l Z.1 hv).symm ▸ vd)
  obtain ⟨reg,sl,_⟩ := UltimateL.Prelim.inaccessible c.C c.sc
  exact hom_star_of_full_ub h.levy h.generic ge c.count c.pc c.omega wd reg sl real sub ub

include ge real good in
/-- In particular, the real-parameter sections of the actual input UB
set, under the internal coordinate-pairing code, are canonical query
outputs with genuine Wilson witnesses. The fixed parameter is any
real of the full relative model, not just a real of an old birth stage. -/
theorem hom_star_of_internal_section_query
    {b param o a p D : N.Domain} (hb : N.mem b (gamma ZE s))
    (out : Output W (s.real ZE) (gamma ZE s) param o a)
    {w₀ : N.Domain} (small : Baire_d J w₀ (s.real ZE)) (digit : Npair_d J w₀ D)
    (sect : Sect_d J (s.real ZE) D b p a) :
    HomStarWitness (C:=c.C) (w:=c.w) (δ:=c.δ) (e:=e) a.val :=
  hom_star_of_internal_reducible_query c h e ge real good s hb out small
    (Reduction.fixed_real_section_reduces W small digit sect)

include ge real good in
/-- Construct both the internal answer and one genuine ordinal-query
code for it, then generate a Wilson birth witness. The parameter used
by the ordinal code need not be the original paired set. -/
theorem internal_section_has_canonical_query_and_witness
    {b p D w₀ : N.Domain} (hb : N.mem b (gamma ZE s)) (hp : N.mem p (s.real ZE))
    (small : Baire_d J w₀ (s.real ZE)) (digit : Npair_d J w₀ D) :
    ∃ (b' q a : N.Domain), N.mem b' (gamma ZE s) ∧ N.IsOrdinal q ∧
      OneCode W (gamma ZE s) b' q a ∧
      Output W (s.real ZE) (gamma ZE s) b' q a ∧ Sect_d J (s.real ZE) D b p a ∧
      HomStarWitness (C:=c.C) (w:=c.w) (δ:=c.δ) (e:=e) a.val := by
  let R₀ := s.real ZE
  have hZF := W
  obtainₛ a,ha := ⟪x ∈ R₀ | ∃ y ∈ R₀, Rp_d(D,p,x,y) ∧ y ∈ b⟫ using J
  have sub : N.MemberSubset a R₀ := fun x hx => ((ha x).mp hx).1
  have sec : Sect_d J R₀ D b p a := by
    refine ⟨hp,?_⟩
    intro x q hx rp
    refine ⟨fun hq => (ha x).mpr ⟨hx,q,?_,rp,hq⟩,?_⟩
    · exact (small.2 q).mpr (rp_type_l J W digit ((small.2 p).mp hp) ((small.2 x).mp hx) rp)
    · intro ax
      obtain ⟨_,y,_,ry,yb⟩ := (ha x).mp ax
      exact (rp_unique_l J W.1 ry rp) ▸ yb
  obtain ⟨b',hb',q,oq,code⟩ := internal_single ZE real good s a
  have out := output_of_code W code sub
  exact ⟨b',q,a,hb',oq,code,out,sec,hom_star_of_internal_section_query c h e ge real good s hb out small digit sec⟩

#print axioms Reduction.map_image_on_all_reals
#print axioms Reduction.reduces_image_on_all_reals
#print axioms Reduction.fixed_real_pair_is_continuous
#print axioms hom_star_of_internal_reducible_query
#print axioms hom_star_of_internal_section_query
#print axioms internal_section_has_canonical_query_and_witness
end UltimateL.Intro.WeakCollapse

