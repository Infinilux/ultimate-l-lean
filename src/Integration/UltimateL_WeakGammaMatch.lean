import UltimateL_MatchedProjection

/-! # Equality of UB collections from a matched real space

Choose the bound in the recipient extension before choosing a homogeneous
relation in the source. Transport the relation and its closed guard separately.
Only the projection of the relation is fixed across bounds.
-/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u

private theorem empty_ub {M : Structure.{u}} (Z : M.Models ZF) (w R b : M.Domain)
    (zero : ∀ x, ¬ M.mem x b) : UniversalBaire (M := M) w R b := by
  intro X τ f top _
  let I := kp_pair_l (ZF.modelsKP Z)
  have hx := top.1.1
  obtainₛ F,hF,graph := ⟪w ↦ X ∈ τ⟫ using I via hx
  obtain ⟨V,hv,none⟩ := top.2 b (fun x h => (zero x h).elim)
  refine ⟨F,⟨fn0_of_function_l (ZF.modelsKP Z) hF,?_⟩,V,hv,?_⟩
  · intro k _ U _ ku p hp x xp
    have u : U = X := ((graph k U).mp ku).2
    exact ⟨x,xp,u.symm ▸ top.1.2.1 p hp x xp⟩
  · intro x xx _
    rw [none x xx]
    exact iff_of_false (fun ⟨u,h,_⟩ => zero u h) (fun ⟨r,_,_,h⟩ => zero r h)

section Matched
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {P U P' U' w floor : M.Domain} {G G' : M.Domain → Prop}
    (o : Cond_order_d M P U P) (g : Generic_d M P U P G)
    (o' : Cond_order_d M P' U' P') (g' : Generic_d M P' U' P' G')
local_alias "A" => extension_l M Z P U P G
local_alias "B" => extension_l M Z P' U' P' G'
local_alias "ZA" => preserves_zf_l o Z g
local_alias "ZB" => preserves_zf_l o' Z g'
local_alias "IA" => kp_pair_l (ZF.modelsKP ZA)
local_alias "IB" => kp_pair_l (ZF.modelsKP ZB)
variable (a : FullMap M A) (b : FullMap M B)
    (groundA : ∀ x, Gval_d M P U P G x (a.map x))
    (groundB : ∀ x, Gval_d M P' U' P' G' x (b.map x))
    {D : Structure.{u}} (ZD : D.Models ZF) (e : FullMap A D) (f : FullMap B D)
    (align : ∀ x, e.map (a.map x) = f.map (b.map x))
    (rows : ∀ (S : M.Domain) (q : D.Domain),
      (∃ t, Fn0_d (a.map w) (a.map S) t ∧ e.map t = q) ↔
      (∃ t, Fn0_d (b.map w) (b.map S) t ∧ f.map t = q))
    (hw : M.IsOmega w) {RA : A.Domain} {RB : B.Domain}
    (sameR : e.map RA = f.map RB)
    (sizeA : M.CardinalLessOrEqual I P floor) (sizeB : M.CardinalLessOrEqual I P' floor)


local_alias "CA" => preserves_zfc_l o C g
local_alias "CB" => preserves_zfc_l o' C g'
variable (pc : Wd_proper_d I) (realA : Baire_d IA (a.map w) RA)
    (realB : Baire_d IB (b.map w) RB)

include groundA groundB ZD align rows hw sameR sizeA sizeB pc realA realB in
theorem transfer_weak_at (ofl : M.IsOrdinal floor) {J : M.Domain} (digits : Npair_d I w J)
    {S : A.Domain} (sub : A.MemberSubset S RA) (tree : TreeBaire ZA (a.map w) RA S)
    (ne : ∃ x, A.mem x S) (V : B.Domain) :
    ∃ T, B.MemberSubset T RB ∧ e.map S = f.map T ∧ ∃ H,
      ClosedProjection ZB (b.map w) RB (b.map J) H T ∧ Represents (b.map w) RB H V := by
  obtain ⟨β,card,_,bij⟩ := ZFC.cardinal_rep_l IB CB V
  obtain ⟨k,inv⟩ := ZF.exists_inverseBijection ZB IB bij
  obtain ⟨α,oa,rfl⟩ := every_ordinal_old Z o' g' b groundB card.1
  obtain ⟨κ,_,rk,inside⟩ := cover_parameters C [α,floor]
  have ok := v_ordinal_l I rk
  have ak := ZF.v_ordinal_height_l Z rk oa (inside α (by simp))
  have fk := ZF.v_ordinal_height_l Z rk ofl (inside floor (by simp))
  have ord := image_ordinal_l a.map a.inj a.full Z.1 (internal_foundation_l o Z g) ok
  obtain ⟨_,_,_,_,me,above,wk,_⟩ := cofinal_normal_lifts C o g a groundA hw pc ord
  have pcA := generic_woodins C hw pc o g a groundA
  obtain ⟨H,sh,pr,hom⟩ := woodin_weak_homogeneous CA pcA realA tree
    (mapped_digits Z ZA a digits) me.1.1 wk
  obtain ⟨x,hx⟩ := ne
  obtain ⟨_,r,_,rb,_⟩ := (pr x (sub _ hx)).mp hx
  obtain ⟨F,L,N,ws,tr,sn,full,keep⟩ := Word.HomogeneousOnTree.extend CA realA sh ⟨r,rb⟩ hom
  have guarded : ClosedProjection ZA (a.map w) RA (a.map J) N S :=
    ⟨F,L,H,ws,tr.1,sh,keep,pr⟩
  let u := a.map κ
  let zf := ZA
  obtainₛ idu,bi := ⟪idₛ(u)⟫ using IA
  have rep := full.represents CA realA wk
    (fun _ _ ul cm => completeOn_of_ed_complete ZA above bi.1 ul cm)
  have base := grounded_of_represents C o g a groundA hw ok fk sizeA rep
  obtain ⟨N',_,matchN,tests⟩ := transfer_grounded_representation C o g o' g'
    a b groundA groundB ZD e f align rows hw sameR sizeA sizeB fk sn base
  obtain ⟨T,eq,st,pr'⟩ := transfer_closed_projection Z ZA ZB ZD a b e f align hw realA
    sameR realB digits sub guarded matchN
  exact ⟨T,st,eq,N',pr',tests V ⟨α,ak,k,inv.1⟩⟩

include groundA groundB ZD align rows hw sameR pc realA realB in
theorem transfer_weak_ub (cnt : ∃ h : Nat → M.Domain, Function.Surjective h)
    {S : A.Domain} (sub : A.MemberSubset S RA) (ub : UniversalBaire (a.map w) RA S) :
    ∃ T, B.MemberSubset T RB ∧ UniversalBaire (b.map w) RB T ∧ e.map S = f.map T := by
  by_cases ne : ∃ x, A.mem x S
  · obtain ⟨l,ol,pa,pb⟩ := common_size_floor C P P'
    obtain ⟨J,digits⟩ := npair_exists_l I Z hw
    have up := transfer_weak_at C o g o' g' a b groundA groundB ZD e f align rows hw sameR
      pa pb pc realA realB ol digits sub ((theorem32_exact CA realA sub).mp ub) ne
    obtain ⟨T,st,eq,_⟩ := up (b.map w)
    refine ⟨T,st,(theorem32_exact CB realB st).mpr ?_,eq⟩
    obtain ⟨h,onto⟩ := cnt
    apply treeBaire_of_closed_projections CB
      (extension_countable_l (B := P') (R := U') (z := P') (G := G') Z h onto) realB
    intro V _ _
    obtain ⟨T',_,eq',N,pr,r⟩ := up V
    obtain rfl := f.inj (eq'.symm.trans eq)
    exact ⟨b.map J,N,mapped_digits Z ZB b digits,pr,r⟩
  · obtain ⟨T,empty⟩ := KP.exists_empty (ZF.modelsKP ZB)
    refine ⟨T,fun x h => (empty x h).elim,empty_ub ZB _ _ _ empty,?_⟩
    apply ZD.1.eq_of_same_members
    intro z
    rw [e.full,f.full]
    exact iff_of_false (fun ⟨x,h,_⟩ => ne ⟨x,h⟩) (fun ⟨x,h,_⟩ => empty x h)

include groundA groundB ZD align rows hw sameR pc realA realB in
/-- Matching on reals and checked sequences determines the entire UB
collection. No cofinal homogeneity hypothesis is needed on either side. -/
theorem weak_gamma_agreement (cnt : ∃ h : Nat → M.Domain, Function.Surjective h)
    {ΓA : A.Domain} {ΓB : B.Domain}
    (topA : TopGamma (M:=A) (a.map w) RA ΓA) (topB : TopGamma (M:=B) (b.map w) RB ΓB) :
    e.map ΓA = f.map ΓB := by
  apply ZD.1.eq_of_same_members _ _
  intro p
  constructor
  · intro hp
    obtain ⟨S,hS,rfl⟩ := (e.full ΓA p).mp hp
    obtain ⟨sub,ub⟩ := (topA S).mp hS
    obtain ⟨T,subT,ubT,eq⟩ := transfer_weak_ub C o g o' g'
      a b groundA groundB ZD e f align rows hw sameR pc realA realB cnt sub ub
    exact (f.full ΓB _).mpr ⟨T,(topB T).mpr ⟨subT,ubT⟩,eq.symm⟩
  · intro hp
    obtain ⟨T,hT,rfl⟩ := (f.full ΓB p).mp hp
    obtain ⟨sub,ub⟩ := (topB T).mp hT
    obtain ⟨S,subS,ubS,eq⟩ := transfer_weak_ub C o' g' o g
      b a groundB groundA ZD f e (fun x => (align x).symm) (fun S q => (rows S q).symm)
      hw sameR.symm pc realB realA cnt sub ub
    exact (e.full ΓA _).mpr ⟨S,(topA S).mpr ⟨subS,ubS⟩,eq.symm⟩

end Matched
end UltimateL.Sealing.Measure

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
open UltimateL.Sealing.Measure

variable (c : Context.{u}) (s : Window c) (a : CountablePresentation c.C s.order s.generic)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "A" => extension_l c.M Z s.P s.U s.P s.J
local_alias "o" => ct_order_l Z s.carrier s.order
local_alias "ZA" => preserves_zf_l o Z s.generic

/-- A real comparison already supplies the missing collection equation
in this very same diagram, without changing the collapse or embeddings. -/
theorem RealCollapseSide.collections {R Γ : A.Domain} (m : RealCollapseSide c s a R)
    (real : Baire_d (kp_pair_l (ZF.modelsKP ZA)) (a.i.map (a.j c.w)) R)
    (top : TopGamma (M := A) (a.i.map (a.j c.w)) R Γ)
    {Λ : (Collapse.extension c m.h).Domain}
    (topB : TopGamma (M := Collapse.extension c m.h) (m.l.map c.w) m.RH Λ) :
    m.e.map Γ = m.f.map Λ := by
  have eq := (copy_omega c.C s.order s.generic c.omega c.woodin s.rank s.carrier a).1
  have rows := checked_sequences_of_real_agreement c s m.h a m.l m.checked m.model m.e m.f
    real m.realH m.reals m.commute
  rw [eq] at real top
  exact weak_gamma_agreement c.C o s.generic (Levy.poset Z m.h.levy) m.h.generic
    a.e m.l a.ground m.checked m.model m.e m.f m.commute rows c.omega m.reals
    c.pc real m.realH c.count top topB

theorem RealCollapseSide.matching {R Γ : A.Domain} (m : RealCollapseSide c s a R)
    (real : Baire_d (kp_pair_l (ZF.modelsKP ZA)) (a.i.map (a.j c.w)) R)
    (top : TopGamma (M := A) (a.i.map (a.j c.w)) R Γ) :
    Nonempty (Match c s a.e R Γ) := by
  obtain ⟨Λ,good⟩ := topGamma_exists (Collapse.zf c m.h) (m.l.map c.w) m.RH
  exact ⟨⟨m.h,m.outer,m.model,m.e,m.f,m.l,m.checked,fun α _ => m.commute α,
    m.l.map c.w,m.RH,Λ,m.realH,good,m.reals,m.collections c s a real top good⟩⟩

end UltimateL.Sealing
