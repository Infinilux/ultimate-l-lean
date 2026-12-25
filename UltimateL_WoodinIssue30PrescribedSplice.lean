import UltimateL_WoodinIssue30PrescribedSplit
/-!
# Propagate a matched prefix to the prescribed whole filter
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
open OrdinaryTailProof
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric

variable {w κ Ω A P R K Q S B U V : M.Domain} {H : M.Domain → Prop}
  (hw : M.IsOmega w) (ord : M.IsOrdinal Ω) (ko : M.mem κ Ω)
  (base : Levy Z w κ A P R) (high : Levy Z w Ω K Q S)
  (gen : Generic_d M Q S Q H)
local_alias "f" => cut P H
variable {N : Structure.{0}} (D : N.Models ZFC) (q : FullMap M N)
  {g : N.Domain → Prop}
local_alias "W" => ZFC.models_zf_l D
local_alias "p₀" => unitMap M

include hw ord ko base high gen in
set_option maxHeartbeats 1300000 in
theorem prescribed_splice (gen' : Generic_d N (q.map P) (q.map R) (q.map P) g)
    (iso : SameExtension Z W p₀ q P R f g)
    (cof : CofinalCardinals C Ω) :
    ∃ G, Generic_d N (q.map Q) (q.map S) (q.map Q) G ∧
      Matched C D p₀ q w Ω Q S H G := by
  have op := Levy.poset Z base
  have oq := Levy.poset W (levy_image Z W q hw base)
  obtain ⟨j,gj⟩ := check_embedding W oq gen'
  obtain ⟨U,V,tail⟩ := ordinary_tail_exists C A Q
  obtain ⟨gen₀,i,t,gi,ht,l,il⟩ :=
    prescribed_split C base high tail gen hw (ord.mem ko) (ord.transitive _ ko)
  obtain ⟨t',all⟩ := lift_tail Z Z W p₀ q (t:=t) op gen₀ oq gen' iso i gi j gj (tail.poset C) ht
  obtain ⟨G,hG,right,ir⟩ := splice_one C D q hw ord ko base high gen' j gj tail t'
  have r := split_pull q right
  rw [em_comap_inv q t] at r
  refine ⟨G,hG,same_star C C D p₀ q hw ord ko high gen hG ?_ cof ?_ ?_⟩
  · exact il.trans_l (Miso_over_d.trans_l all ir.symm_l)
  · exact cover_of_common_tail C D p₀ q hw ord ko base high hG (front_of_same Z W p₀ q op gen₀ iso)
      right.front (fun u h => (gen₀.proper _ h).1) l r
  · exact cover_of_common_tail C C q p₀ hw ord ko base high gen
      (front_of_same W Z q p₀ oq gen' (Miso_over_d.symm_l iso))
      l.front (fun u h => (gen'.proper _ h).1) r l

#print axioms prescribed_splice
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
