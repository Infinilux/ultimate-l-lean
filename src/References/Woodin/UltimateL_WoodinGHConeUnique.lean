import UltimateL_WoodinGHConeTerms

/-! Uniqueness by minimality, including at nonstandard codes. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {ω R N P o a X G : M.Domain} (real : Baire_d J ω R)
    (np : Npair_d J ω N) (zero : ∀ z, ¬ M.mem z o) (ow : M.mem o ω)
    (resp : GhResponses (M := M) ω R P)

variable (least : GhLeastTerms Z ω R N P o a G)

include real np zero least in
theorem gh_term_unique {k y z} (ky : Rd_entry_d (M := M) k y G) (kz : Rd_entry_d k z G) :
    y = z := by
  obtainₛ W,h := ⟪ω ∪ R⟫
  obtainₛ D,_rel,read := ⟪j,x ∈ W | rd_entry0_sat_l(j,x,G) ∧
    ∀ t, rd_entry0_sat_l(j,t,G) → GhEqual(x,t)⟫ using J
  have cl : GhTermClosed Z ω R N P o a D := by
    intro j jw x xr hx
    refine (read j x).mpr ⟨(h j).mpr (.inl jw),(h x).mpr (.inr xr),?_,?_⟩
    · apply (gh_terms_fixed Z least jw xr).mpr
      rcases hx with e | ⟨i,iw,u,uw,v,vw,tag,c,cr,r,rr,uc,vr,op⟩
      · exact .inl e
      exact .inr ⟨i,iw,u,uw,v,vw,tag,c,cr,r,rr,((read u c).mp uc).2.2.1,
        ((read v r).mp vr).2.2.1,op⟩
    intro t jt
    have tr := ((least j t).mp jt).2.1
    have ht := (gh_terms_fixed Z least jw tr).mp jt
    rcases hx with ⟨e,xa⟩ | ⟨i,iw,u,uw,v,vw,⟨l,_,m,mw,p,q,s⟩,c,cr,r,rr,uc,vr,op⟩
    · rcases ht with ⟨_,ta⟩ | ⟨_,_,_,_,_,_,⟨_,_,m,_,_,_,s⟩,_⟩
      · exact xa.trans ta.symm
      · exact (zero m (e ▸ s.predecessor_mem)).elim
    · rcases ht with ⟨e,_⟩ | ⟨i',_,u',_,v',_,⟨l',_,m',_,p',q',s'⟩,d,_,b,_,ud,vb,op'⟩
      · exact (zero m (e ▸ s.predecessor_mem)).elim
      obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 ((real.1.isOrdinal K).mem mw) s s'
      obtain ⟨rfl,rfl⟩ := np_injective_l J np q q'
      obtain ⟨rfl,rfl⟩ := np_injective_l J np p p'
      obtain rfl := ((read _ _).mp uc).2.2.2 d ud
      obtain rfl := ((read _ _).mp vr).2.2.2 b vb
      exact gh_operation_unique Z real zero xr tr op op'
  exact ((read k y).mp (((least k y).mp ky).2.2 D cl)).2.2.2 z kz

include real np least in
theorem gh_terms_range_closed (X : M.Domain)
    (law : ∀ x, M.mem x X ↔ M.mem x R ∧ ∃ u, M.mem u ω ∧ Rd_entry_d u x G) :
    GhClosedReals Z ω R N P o X := by
  refine ⟨fun x hx => ((law x).mp hx).1,?_⟩
  intro i iw c cx x xx y yr op
  obtain ⟨cr,u,uw,uc⟩ := (law c).mp cx
  obtain ⟨xr,v,vw,vx⟩ := (law x).mp xx
  obtain ⟨l,lw,p⟩ := np_total_l J np uw vw
  obtain ⟨m,mw,q⟩ := np_total_l J np iw lw
  obtain ⟨k,s,kw⟩ := real.1.1.2 m mw
  exact (law y).mpr ⟨yr,k,kw,(gh_terms_fixed Z least kw yr).mpr (.inr
    ⟨i,iw,u,uw,v,vw,⟨l,lw,m,mw,p,q,s⟩,c,cr,x,xr,uc,vx,op⟩)⟩

#print axioms gh_term_unique
#print axioms gh_terms_range_closed
end UltimateL.Intro.RankMarker
