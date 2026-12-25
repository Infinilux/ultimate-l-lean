import UltimateL_WoodinOrdinarySignedRealization

/-!
# Ambient realization of the product and Lévy comparison

We work inside a ZF background and over a coded transitive ZFC set
model. The product generic is a genuine background set. Its pushed
ordinary filter is again a background set; both extension quotients
are realized on one and the same transitive set, pointwise over the
ground. The standard bounded union there is the original background
product real predicate, with literal equality of real parameters.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
universe u

private theorem inverse_full {D E : Structure.{u}} {f : D.Domain → E.Domain}
    (mem : ∀ a b, D.mem a b ↔ E.mem (f a) (f b))
    (inj : Function.Injective f) (onto : Function.Surjective f) :
    ∃ i : FullMap E D, (∀ x, i.map (f x) = x) ∧ ∀ y, f (i.map y) = y := by
  obtain ⟨i,r⟩ := Classical.axiomOfChoice onto
  have l (x : D.Domain) := inj (r (f x))
  refine ⟨⟨i,fun x y eq => (r x).symm.trans ((congrArg f eq).trans (r y)),?_⟩,l,r⟩
  intro x y
  constructor
  · intro hy
    exact ⟨f y,(r x) ▸ ((mem y (i x)).mp hy),l y⟩
  · rintro ⟨z,hz,rfl⟩
    exact (mem (i z) (i x)).mpr (by rw [r,r]; exact hz)

variable {M : Structure.{u}} (W : M.Models ZF) {c X R : M.Domain}
  (source : Smem_d (kp_pair_l (ZF.modelsKP W)) c X R) (trans : M.TransitiveSet X)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "N" => smdl_structure_l I (R := R) (And.left (And.right (And.left source)))
variable (C : (N).Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
variable {w δ A K P T Q S F : (N).Domain} {H₀ : M.Domain}
local_alias "G" => (fun p : (N).Domain => M.mem p.val H₀)
include trans C

/-- The external predicate defining the push is represented by a set
in the background. No extra generic or powerset closure is needed. -/
theorem push_background (dense : Dmap_d P T P Q S Q F)
    (generic : Gset_d P.val T.val P.val X H₀)
    (hg : Generic_d N Q S Q (Push_generic_d Q S F G)) :
    ∃ H₁ : M.Domain, Gset_d Q.val S.val Q.val X H₁ ∧
      (fun q : (N).Domain => M.mem q.val H₁) = Push_generic_d Q S F G := by
  obtain ⟨sub,_⟩ := (source.generic_code_l I W.1 trans (ZF.modelsKP Z) P T P H₀).mp generic
  have inj : Function.Injective (Subtype.val : (N).Domain → M.Domain) :=
    fun _ _ e => Subtype.ext e
  have full := smem_full_l I source trans
  have mem {a b : (N).Domain} : M.mem a.val b.val ↔ (N).mem a b :=
    @image_member_l N M Subtype.val inj full a b
  have edge := @image_entry_iff_l N M Subtype.val inj full (KP.exists_pair (ZF.modelsKP Z)) W.1
  let B := Q.val
  let Fv := F.val
  let Sv := S.val
  obtainₛ H₁,read := ⟪q ∈ B | ∃ p ∈ H₀, ∃ y ∈ B, entry_sat_l(p,y,Fv) ∧ entry_sat_l(y,q,Sv)⟫
  have eq : (fun q : (N).Domain => M.mem q.val H₁) = Push_generic_d Q S F G := by
    funext q
    apply propext
    constructor
    · intro hq
      obtain ⟨qb,p,hp,y,hy,py,yq⟩ := (read q.val).mp hq
      obtain ⟨a,_,rfl⟩ := (full P p).mp (sub p hp)
      obtain ⟨b,_,rfl⟩ := (full Q y).mp hy
      exact ⟨mem.mp qb,a,b,hp,(edge a b F).mpr py,(edge b q S).mpr yq⟩
    · rintro ⟨qb,p,y,hp,py,yq⟩
      exact (read q.val).mpr ⟨mem.mpr qb,p.val,hp,y.val,mem.mpr (dense.domain p y py).2.1,
        (edge p y F).mp py,(edge y q S).mp yq⟩
  refine ⟨H₁,(source.generic_code_l I W.1 trans (ZF.modelsKP Z) Q S Q H₁).mpr
    ⟨fun q hq => ((read q).mp hq).1,?_⟩,eq⟩
  rw [eq]
  exact hg


/-- Both quotient models have exactly the same transitive range Y in
the background. The identity of the two copies of every interpreted
name is explicit, and the copy of the standard Lévy ℝ* picks out
precisely the old background product reals. -/
theorem ordinary_background (a : Ladder Z w δ A)
    (prod : Fp_product_d Z w A P T) (hi : Levy Z w δ K Q S)
    (generic : Gset_d P.val T.val P.val X H₀) :
    ∃ (F : (N).Domain) (H₁ Y : M.Domain),
      Dmap_d P T P Q S Q F ∧ Sliced Z w A δ F ∧
      Gset_d Q.val S.val Q.val X H₁ ∧ M.TransitiveSet Y ∧
      let H := Push_generic_d Q S F G
      let E := extension_l N Z Q S Q H
      let D := extension_l N Z P T P G
      (fun q : (N).Domain => M.mem q.val H₁) = H ∧ Pull_generic_d N F H = G ∧
      ∃ (f : D.Domain → E.Domain) (g : FullMap D M) (h : FullMap E M) (U : E.Domain),
        Relabel Z P T Q S F G H f ∧ (∀ x, h.map (f x) = g.map x) ∧
        (∀ a x, Gval_d N Q S Q H a x → h.map x = a.val) ∧
        (∀ y, M.mem y Y ↔ ∃ x, g.map x = y) ∧ (∀ y, M.mem y Y ↔ ∃ x, h.map x = y) ∧
        (∀ y, E.mem y U ↔ StandardRStar Z w δ Q S H y) ∧
        (∀ x, M.mem x (h.map U) ↔ Rp_bg_d W source Z w A T H₀ x) := by
  have gg := ((source.generic_code_l I W.1 trans (ZF.modelsKP Z) P T P H₀).mp generic).2
  obtain ⟨F,dense,cuts,hg,pull,f,iso,_,r,t,V,name,_,rv,_,star⟩ :=
    ordinary_rstar_of_ladder C a prod hi gg
  obtain ⟨H₁,g₁,repr⟩ := push_background W source trans C dense generic hg
  obtain ⟨Y,j,ty,range,inj,full,fixed,onto⟩ :=
    bg_extension_l W source trans Z (prod.order_l Z) generic
  have read := name.background_image_l W source trans Z a.omega a.seq prod generic rv j inj full fixed
  obtain ⟨i,left,_⟩ := inverse_full iso.mem iso.inj iso.onto
  refine ⟨F,H₁,Y,dense,cuts,g₁,ty,?_⟩
  intro H E D
  let g : FullMap D M := ⟨j,inj,full⟩
  let h : FullMap E M := i.composed g
  have same (x : D.Domain) : h.map (f x) = g.map x := congrArg j (left x)
  have rg (y : M.Domain) : M.mem y Y ↔ ∃ x, g.map x = y :=
    ⟨onto y,by rintro ⟨x,rfl⟩; exact range x⟩
  refine ⟨repr,pull,f,g,h,f V,iso,same,?_,rg,?_,star,?_⟩
  · intro b x bx
    obtain ⟨z,rfl⟩ := iso.onto x
    exact (same z).trans (fixed b z ((iso.over b z).mpr bx))
  · intro y
    rw [rg]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨f x,same x⟩
    · rintro ⟨x,rfl⟩
      exact ⟨i.map x,rfl⟩
  · intro x
    rw [same]
    exact read x

#print axioms push_background
#print axioms ordinary_background
end UltimateL.Intro.WeakCollapse.ProductLevy
