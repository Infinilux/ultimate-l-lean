import UltimateL_WoodinKWHCBirth
import UltimateL_WoodinGHHullReflect

/-! Joint capture of a real and a specified subset of any small
ground carrier. The latter can be a generic for a *previous* bounded
Lévy stage. Its set of conditions need not itself be HC. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 810000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.ProductLevy
variable {R : M.Domain} (real : Baire_d J w R)
  (birth : ∀ x, M.mem x R → GhKWCollapseBirth C e Ω x)
include real birth

include small

theorem gh_kw_capture {x F : M.Domain} {Q a : N.Domain} (xr : M.mem x R)
    (sub : M.MemberSubset F (e.map Q)) (sz : N.CardinalLessOrEqual I Q a)
    (low : M.mem (e.map a) Ω) :
    ∃ v κ D O, N.IsOmega v ∧ N.IsUncountableCardinal I v κ ∧ N.mem a κ ∧ M.mem (e.map κ) Ω ∧
    Fseq_space_d I v κ D ∧ Cond_order_d N D O D ∧
    (∀ q r, Entry_d N q r O ↔ N.mem q D ∧ N.mem r D ∧ N.MemberSubset r q) ∧
    ∃ G, Generic_d N D O D G ∧ ∃ k : FullMap (extension_l N W D O D G) M,
      (∀ a y, Gval_d N D O D G a y → k.map y = e.map a) ∧
      ∃ t Y, k.map t = x ∧ k.map Y = F := by
  obtain ⟨f,fi⟩ := sz
  have inj : M.IsSetInjectionFromTo J (e.map f) (e.map Q) (e.map a) :=
    image_injection_l e.map e.inj e.full fi
  let μ := e.map a
  let h := e.map f
  obtainₛ B,read := ⟪j ∈ μ | ∃ q ∈ F, rd_entry0_sat_l(q,j,h)⟫
  have bo := small.one.1.mem low
  have bh := gh_counted_subset Z real.1 bo.transitive ((small.one.2 μ bo).mp low)
    (show M.MemberSubset B μ from fun j hj => ((read j).mp hj).1)
  have xh := (gh_counted_omega_reals Z real.1).2 x (fn0_of_function_l K ((real.2 x).mp xr))
  obtain ⟨A,tr,cnt,xa,ba⟩ := gh_hull_support Z real.1 xh bh
  obtainₛ U,pair := ⟪{x,B}⟫
  have ua : M.MemberSubset U A := by
    intro y hy
    rcases (pair y).mp hy with rfl|rfl
    · exact xa
    · exact ba
  obtain ⟨n,κ,D,O,hw,card,ak,klt,sp,ord,rd,G,gg,k,fix,u,ku⟩ :=
    gh_kw_hc_birth Z C e real birth (gh_counted_subset Z real.1 tr cnt ua) a low
  let E := extension_l N W D O D G
  have we := preserves_zf_l ord W gg
  obtain ⟨t,_,tx⟩ := (k.full u x).mp (ku.symm ▸ (pair x).mpr (.inl rfl))
  obtain ⟨b,_,kb⟩ := (k.full u B).mp (ku.symm ▸ (pair B).mpr (.inr rfl))
  obtain ⟨q,qg⟩ := gg.inhabited
  obtain ⟨i,ic,_,_⟩ := check_map_l ord W gg qg
  have ground c : k.map (i c) = e.map c := fix c (i c)
    ((gval_check_map_l ord W gg qg i ic c (i c)).mpr rfl)
  let Q' := i Q
  let h' := i f
  obtainₛ Y,yr := ⟪p ∈ Q' | ∃ j ∈ b, rd_entry0_sat_l(p,j,h')⟫
  have entry p j : Entry_d E p j h' ↔ Entry_d M (k.map p) (k.map j) h := by
    have same := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP we)) Z.1 p j (i f)
    rw [ground] at same
    exact same
  refine ⟨n,κ,D,O,hw,card,ak,klt,sp,ord,rd,G,gg,k,fix,t,Y,tx,Z.1.eq_of_same_members _ _ ?_⟩
  intro p
  constructor
  · intro hp
    obtain ⟨r,ry,rfl⟩ := (k.full Y p).mp hp
    obtain ⟨_,j,jb,rj⟩ := (yr r).mp ry
    have jB : M.mem (k.map j) B := kb ▸ k.mem.mpr jb
    obtain ⟨_,s,sf,sj⟩ := (read _).mp jB
    exact (inj.2 s (k.map r) (k.map j) sj ((entry r j).mp rj)) ▸ sf
  · intro pf
    have pq : M.mem p (k.map Q') := (ground Q).symm ▸ sub p pf
    obtain ⟨r,rq,rfl⟩ := (k.full Q' p).mp pq
    obtain ⟨j,jm,rj⟩ := inj.1.2.2 _ (sub _ pf)
    have jb : M.mem j (k.map b) := kb.symm ▸ (read j).mpr ⟨jm,k.map r,pf,rj⟩
    obtain ⟨l,lb,rfl⟩ := (k.full b j).mp jb
    exact (k.full Y _).mpr ⟨r,(yr r).mpr ⟨rq,l,lb,(entry r l).mpr rj⟩,rfl⟩

#print axioms gh_kw_capture
end UltimateL.Intro.RankMarker
