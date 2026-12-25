import UltimateL_WoodinProductLevyStages

/-!
# Product reals = standard derived-model ℝ*

For H the image generic on Col(ω,<δ), take the literal union of the
reals of M[H↾α] over ALL α < δ. It is not the full set of reals of M[H].
The comparison theorem realizes this union by an actual name in M,
starting with YesMetaZFC's product-reals name. This avoids any use of
regularity at a countably cofinal limit.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
universe u
variable {M : Structure.{u}}

/-- Membership in the union of the ordinary bounded generic reals.
The witness descends as a function ω → ω on the bounded side, not just
as some name for an arbitrary element of the full extension. -/
def StandardRStar (Z : M.Models ZF) (w δ Q S : M.Domain) (H : M.Domain → Prop)
    (x : (extension_l M Z Q S Q H).Domain) : Prop :=
  ∃ α K D V, M.mem α δ ∧ Levy Z w α K D V ∧
    Generic_d M D V D (fun q => M.mem q D ∧ H q) ∧
    Born Z w D V Q S (fun q => M.mem q D ∧ H q) H x

variable (cm : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l cm
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ A U P R Q S F K : M.Domain} {G H : M.Domain → Prop}

/-- Bidirectional comparison for one fixed full name relabelling.
The reverse direction raises an arbitrary bounded Lévy real to one
of the cofinal slices obtained from density, then takes its inverse. -/
theorem rp_iff_standard (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (fa : M.IsSetFunctionFromTo I A w U) (prod : Fp_product_d Z w A P R)
    (hi : Levy Z w δ K Q S) (dense : Dmap_d P R P Q S Q F)
    (blocks : Sliced Z w A δ F) (gg : Generic_d M P R P G) (hg : Generic_d M Q S Q H)
    (pull : Pull_generic_d M F H = G) {f} (full : Relabel Z P R Q S F G H f)
    (x : (extension_l M Z P R P G).Domain) :
    Rp_value_d Z w A P R G x ↔ StandardRStar Z w δ Q S H (f x) := by
  constructor
  · rintro ⟨n,C,T,b,hn,pre,j,ground,τ,y,ty,tx,fn⟩
    obtain ⟨s⟩ := blocks n hn C T pre.stage
    obtain ⟨_,gr,_,_,_,_,_,_,_,atCut⟩ := slice_match cm hw od fa prod hi gg hg pull full hn pre.stage s
    exact ⟨s.α,s.K,s.D,s.V,s.lt,s.low,gr,(atCut x).mp ⟨τ,y,j w,ty,tx,ground w,fn⟩⟩
  · rintro ⟨α,K₀,D,V,ad,low,_,atLow⟩
    obtain ⟨n,C,T,hn,pre,s,le⟩ := slice_cofinal cm hw od fa prod hi dense blocks ad
    obtain ⟨gl,gr,_,_,_,_,_,_,_,atCut⟩ := slice_match cm hw od fa prod hi gg hg pull full hn pre s
    have raised := raise_born cm low s.low (od.mem ad) le hw gr atLow
    obtain ⟨τ,y,ν,ty,tx,hν,fn⟩ := (atCut x).mpr raised
    obtain ⟨j,ground⟩ := Classical.axiomOfChoice (gval_exists_l Z gl)
    have eq := hν.unique_l (pre.order_l Z) Z gl (ground w)
    subst ν
    exact pre.real_value_l Z hw hn fa prod gg j ground ty tx fn

/-- Starting with a generic for the actual finite-support product,
obtain its canonical image generic H, an isomorphism over the ground,
the exact real-set equivalence, and a **single name** whose H-value
has precisely the standard derived-model reals as its members. -/
theorem product_levy_rstar (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (fa : M.IsSetFunctionFromTo I A w U) (prod : Fp_product_d Z w A P R)
    (hi : Levy Z w δ K Q S) (dense : Dmap_d P R P Q S Q F)
    (blocks : Sliced Z w A δ F) (gg : Generic_d M P R P G) :
    let H := Push_generic_d Q S F G
    let E := extension_l M Z Q S Q H
    Generic_d M Q S Q H ∧ Pull_generic_d M F H = G ∧
      ∃ f, Relabel Z P R Q S F G H f ∧
        (∀ x, Rp_value_d Z w A P R G x ↔ StandardRStar Z w δ Q S H (f x)) ∧
        ∃ r t X, Rp_name_d Z w A P r ∧ Nmap_d M F r t ∧
          Qval_d M P R P G r X ∧ Qval_d M Q S Q H t (f X) ∧
          ∀ y, E.mem y (f X) ↔ StandardRStar Z w δ Q S H y := by
  intro H E
  obtain ⟨b,hb,top⟩ := Levy.top Z hw hi
  have op := prod.order_l Z
  have oq := Levy.poset Z hi
  have hg : Generic_d M Q S Q H := (dense.push_extension_l Z op oq hb top gg).1
  have pull : Pull_generic_d M F H = G := dense.pull_push_l Z op oq gg
  obtain ⟨_,f,full⟩ := relabel_of_pull Z op oq dense hg pull
  have read := rp_iff_standard cm hw od fa prod hi dense blocks gg hg pull full
  obtain ⟨r,name⟩ := rp_name_exists_l Z hw fa prod
  obtain ⟨X,rx,ext⟩ := name.value_l Z hw fa prod gg
  obtain ⟨t,rt⟩ := nmap_exists_l M Z F r
  refine ⟨hg,pull,f,full,read,r,t,X,name,rt,rx,full.values X r t rx rt,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := full.onto y
  exact (full.mem x X).symm.trans ((ext x).trans (read x))

#print axioms rp_iff_standard
#print axioms product_levy_rstar

end UltimateL.Intro.WeakCollapse.ProductLevy
