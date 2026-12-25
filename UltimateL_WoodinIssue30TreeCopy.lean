import UltimateL_WoodinIssue30RunImage
/-!
# Issue 30: a pointed tree can be reconstructed in the other model

Only the old real domain has to agree. Choose any old branch,
transport that real, its stem and its integer program, and separate
the positive predictions on comparable words. This avoids requiring
a common enumeration of the words or a common powerset of the reals.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


open Relative
variable {N : Structure.{0}} (ZN : N.Models ZF) (d : FullMap M N)
  {w L : M.Domain} (hw : M.IsOmega w) (sp : Fseq_space_d I w w L)
  (ψ : Rt_form_m 4)
local_alias "τ" => issue30FiniteSchema ψ

set_predicate Issue30Recode / issue30Recode_m (w L h e a t) in M :=
  ⟪Issue30Comp(a,t) ∧ ∃ b ∈ w, Issue30Run[τ] (L,h,e,t,b) ∧ Formula.satisfies_isOrdinalOne_iff(b)⟫

theorem issue30_recode {p h e a : M.Domain} (sub : M.MemberSubset p L)
    (comp : ∀ s, M.mem s p → Issue30Comp (M:=M) a s)
    (read : ∀ t, M.mem t L → Issue30Comp (M:=M) a t →
        ∃ b, M.mem b w ∧ Issue30Run τ L h e t b ∧
          (∀ c, M.mem c w → Issue30Run τ L h e t c → c = b) ∧
          (M.IsOrdinalOne b ↔ M.mem t p) ∧ ((∀ i, ¬ M.mem i b) ↔ ¬ M.mem t p)) :
    ∀ t, M.mem t p ↔ M.mem t L ∧ Issue30Recode ψ w L h e a t := by
  intro t
  constructor
  · intro tp
    obtain ⟨b,bw,hit,_,pos,_⟩ := read t (sub t tp) (comp t tp)
    exact ⟨sub t tp,comp t tp,b,bw,hit,pos.mpr tp⟩
  · rintro ⟨tl,co,b,bw,hit,one⟩
    obtain ⟨c,_,_,only,pos,_⟩ := read t tl co
    exact pos.mp (only b bw hit ▸ one)

include hw sp ZN in
theorem issue30_recode_image {h e a t : M.Domain} :
    Issue30Recode ψ w L h e a t ↔
      Issue30Recode ψ (d.map w) (d.map L) (d.map h) (d.map e) (d.map a) (d.map t) := by
  constructor
  · rintro ⟨co,b,bw,run,one⟩
    exact ⟨(issue30_comp_image d).mp co,d.map b,d.mem.mpr bw,
      (issue30_run_image Z ZN d hw sp ψ).mp run,(issue30_one_image Z ZN d).mp one⟩
  · rintro ⟨co,b,bw,run,one⟩
    obtain ⟨c,cw,rfl⟩ := (d.full _ _).mp bw
    exact ⟨(issue30_comp_image d).mpr co,c,cw,(issue30_run_image Z ZN d hw sp ψ).mpr run,
      (issue30_one_image Z ZN d).mpr one⟩

variable {V : Structure.{0}} (ZV : V.Models ZF) (e : FullMap V N)
  {v T : V.Domain} (hv : V.IsOmega v) (fs : Fseq_space_d (kp_pair_l (ZF.modelsKP ZV)) v v T)
include hw sp hv fs ZN

theorem issue30_same_words : d.map w = e.map v ∧ d.map L = e.map T := by
  have w' := image_omega_kp_l d.map d.inj d.full Z (ZF.modelsKP ZN) hw
  have v' := image_omega_kp_l e.map e.inj e.full ZV (ZF.modelsKP ZN) hv
  have x := image_fseq_l Z ZN d.map d.inj d.full hw w' sp
  have y := image_fseq_l ZV ZN e.map e.inj e.full hv v' fs
  have eq := w'.eq_l ZN.1 v'
  rw [eq] at x
  exact ⟨eq,ZN.1.eq_of_same_members _ _ (fun t => (x t).trans (y t).symm)⟩

theorem issue30_pointed_copy {R : M.Domain} {Q : V.Domain}
    (real : Baire_d I w R)
    (common : d.map R = e.map Q) {p : M.Domain} (pt : Issue30Pointed Z τ w L p) :
    ∃ q, d.map p = e.map q := by
  obtain ⟨ew,el⟩ := issue30_same_words Z ZN d hw sp ZV e hv fs
  obtain ⟨t,tp⟩ := pt.1.2.1
  obtain ⟨h,_,fh,_,br,_⟩ := pt.1.2.2 t tp
  obtain ⟨i,iw,a,al,_,co,out⟩ := pt.2 h fh br
  have decode := issue30_recode ψ pt.1.1.1 co out
  have hr := d.mem.mpr ((real.2 _).mpr fh)
  have ei := d.mem.mpr iw
  have ea := d.mem.mpr al
  rw [common] at hr
  rw [ew] at ei
  rw [el] at ea
  obtain ⟨g,_,eg⟩ := (e.full _ _).mp hr
  obtain ⟨j,_,ej⟩ := (e.full _ _).mp ei
  obtain ⟨b,_,eb⟩ := (e.full _ _).mp ea
  obtainₛ q, read := ⟪s ∈ T | Issue30Recode[ψ] (v,T,g,j,b,s)⟫
  refine ⟨q,ZN.1.eq_of_same_members _ _ ?_⟩
  intro r
  constructor
  · intro rp
    obtain ⟨s,ps,rfl⟩ := (d.full _ _).mp rp
    obtain ⟨sl,ok⟩ := (decode s).mp ps
    have ds := d.mem.mpr sl
    rw [el] at ds
    obtain ⟨l,lt,eq⟩ := (e.full _ _).mp ds
    have high := (issue30_recode_image Z ZN d hw sp ψ).mp ok
    rw [ew,el,← eg,← ej,← eb,← eq] at high
    rw [← eq]
    exact e.mem.mpr ((read l).mpr ⟨lt,(issue30_recode_image ZV ZN e hv fs ψ).mpr high⟩)
  · intro rq
    obtain ⟨s,qs,rfl⟩ := (e.full _ _).mp rq
    obtain ⟨st,ok⟩ := (read s).mp qs
    have es := e.mem.mpr st
    rw [← el] at es
    obtain ⟨l,ll,eq⟩ := (d.full _ _).mp es
    have high := (issue30_recode_image ZV ZN e hv fs ψ).mp ok
    rw [eg,ej,eb,← ew,← el,← eq] at high
    rw [← eq]
    exact d.mem.mpr ((decode l).mpr ⟨ll,(issue30_recode_image Z ZN d hw sp ψ).mpr high⟩)

#print axioms issue30_pointed_copy
end UltimateL.Intro.WeakCollapse
