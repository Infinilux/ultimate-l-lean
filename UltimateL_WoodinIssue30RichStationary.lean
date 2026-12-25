import UltimateL_WoodinIssue30RichFunctions
/-! # Finite sequence stationarity and tower conditions are local to a rich cut. -/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K

open UltimateL.Sealing
namespace Rich
variable (z : N.Models ZFC) (km : M.Models KP) {e : FullMap N M}
local_alias "kN" => ZF.modelsKP (ZFC.models_zf_l z)
local_alias "iN" => kp_pair_l kN
local_alias "iM" => kp_pair_l km
variable {F A' B' S' w' V' : N.Domain}
include z km

omit z km in
theorem un (e : FullMap N M) (u : N.IsUnionOf B' A') : M.IsUnionOf (e.map B') (e.map A') := by
  intro x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := (e.full B' x).mp h
    obtain ⟨a,ha,ya⟩ := (u y).mp hy
    exact ⟨e.map a,e.mem.mpr ha,e.mem.mpr ya⟩
  · rintro ⟨a,ha,xa⟩
    obtain ⟨b,hb,rfl⟩ := (e.full A' a).mp ha
    obtain ⟨y,hy,rfl⟩ := (e.full b x).mp xa
    exact e.mem.mpr ((u y).mpr ⟨b,hb,hy⟩)

theorem closed (r : Rich e) :
    Fs_closed_d iN w' F A' ↔ Fs_closed_d iM (e.map w') (e.map F) (e.map A') := by
  constructor
  · intro h n s x hn fs sx
    obtain ⟨i,hi,rfl⟩ := (e.full w' n).mp hn
    obtain ⟨g,rfl,fg⟩ := r.fn_pull z km fs
    obtain ⟨p,pair,hp⟩ := sx
    obtain ⟨d,hd,rfl⟩ := (e.full F p).mp hp
    obtain ⟨a,b,ab,ea,rfl⟩ := image_kpair_pull_l kN km.1 e.map e.inj e.full pair
    obtain rfl := e.inj ea
    exact e.mem.mpr (h i a b hi fg ⟨d,ab,hd⟩)
  · intro h i s a hi fs sa
    exact e.mem.mp (h _ _ _ (e.mem.mpr hi) ((fn z km e).mp fs)
      ((link_entry kN km.1 e s a F).mp sa))

theorem stationary (r : Rich e) (seq' : Fseq_space_d iN w' B' S') :
    Fs_stationary_d iN w' B' S' A' ↔
      Fs_stationary_d iM (e.map w') (e.map B') (e.map S') (e.map A') := by
  constructor
  · rintro ⟨_,sub,⟨a,ha⟩,hit⟩
    refine ⟨r.seq z km seq',?_,⟨e.map a,e.mem.mpr ha⟩,?_⟩
    · intro b hb x hx
      obtain ⟨c,hc,rfl⟩ := (e.full A' b).mp hb
      obtain ⟨y,hy,rfl⟩ := (e.full c x).mp hx
      exact e.mem.mpr (sub c hc y hy)
    · intro f hf
      obtain ⟨g,rfl,hg⟩ := r.fn_pull z km hf
      obtain ⟨c,hc,cc⟩ := hit g hg
      exact ⟨e.map c,e.mem.mpr hc,(r.closed z km).mp cc⟩
  · rintro ⟨_,sub,⟨a,ha⟩,hit⟩
    obtain ⟨b,hb,rfl⟩ := (e.full A' a).mp ha
    refine ⟨seq',fun c hc x hx => e.mem.mp (sub _ (e.mem.mpr hc) _ (e.mem.mpr hx)),⟨b,hb⟩,?_⟩
    intro f hf
    obtain ⟨c,hc,cc⟩ := hit _ ((fn z km e).mp hf)
    obtain ⟨d,hd,rfl⟩ := (e.full A' c).mp hc
    exact ⟨d,hd,(r.closed z km).mpr cc⟩

theorem cond (r : Rich e) (hw : N.IsOmega w') :
    Ct_cond_d iN w' V' A' ↔ Ct_cond_d iM (e.map w') (e.map V') (e.map A') := by
  obtainₛ U,union := ⟪⋃ A'⟫
  obtain ⟨S,space⟩ := ZF.fseq_space_exists_l iN (ZFC.models_zf_l z) hw U
  have u := un e union
  have s := r.seq z km space
  constructor
  · rintro ⟨⟨av,X,B,ux,st⟩,small⟩
    have eq : X = U := kN.1.eq_of_same_members _ _ (fun t => (ux t).trans (union t).symm)
    subst X
    have eq : B = S := kN.1.eq_of_same_members _ _ (fun t => (st.1 t).trans (space t).symm)
    subst B
    refine ⟨⟨e.mem.mpr av,_,_,u,(r.stationary z km space).mp st⟩,?_⟩
    intro a ha
    obtain ⟨b,hb,rfl⟩ := (e.full A' a).mp ha
    exact (r.aleph z km).mp (small b hb)
  · rintro ⟨⟨av,X,B,ux,st⟩,small⟩
    have eq : X = e.map U := km.1.eq_of_same_members _ _ (fun t => (ux t).trans (u t).symm)
    subst X
    have eq : B = e.map S := km.1.eq_of_same_members _ _ (fun t => (st.1 t).trans (s t).symm)
    subst B
    exact ⟨⟨e.mem.mp av,U,S,union,(r.stationary z km space).mpr st⟩,
      fun a ha => (r.aleph z km).mpr (small _ (e.mem.mpr ha))⟩

end Rich
#print axioms Rich.cond
end UltimateL.Intro.WeakCollapse.Steel66
