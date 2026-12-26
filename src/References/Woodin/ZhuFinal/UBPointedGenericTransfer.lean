import UBPointedDenseEmbedding
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2200000

/-- Transfer a genuine generic along an actual dense inclusion-order
embedding. Densets met are actual ground sets. -/
theorem vp_generic_image {P L Q N k : M.Domain} {G : M.Domain → Prop}
    (po : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (qo : ∀ p q,Rd_entry_d p q N ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    (kf : M.IsSetFunctionFromTo J k Q P)
    (refl : ∀ t u p q,Rd_entry_d t p k → Rd_entry_d u q k →
      (M.MemberSubset t u ↔ M.MemberSubset p q))
    (dense : ∀ p,M.mem p P → ∃ t q,M.mem t Q ∧ Rd_entry_d t q k ∧ M.MemberSubset q p)
    (gen : Generic_d M Q N Q G) :
    Generic_d M P L P (fun p=>M.mem p P ∧ ∃ t b,G t ∧ Rd_entry_d t b k ∧ M.MemberSubset b p) := by
  let H := fun p : M.Domain=>M.mem p P ∧ ∃ t b,G t ∧ Rd_entry_d t b k ∧ M.MemberSubset b p
  change Generic_d M P L P H
  refine ⟨fun p ph=>⟨ph.1,fun e=>KP.mem_irrefl_d K P (e ▸ ph.1)⟩,?_,?_,?_,?_⟩
  · obtain ⟨t,tg⟩ := gen.inhabited
    obtain ⟨p,pP,tp⟩ := kf.2.2 t (gen.proper t tg).1
    exact ⟨p,pP,t,p,tg,tp,fun _ h=>h⟩
  · rintro p q ⟨pp,t,b,tg,tb,bp⟩ qq pq
    exact ⟨qq,t,b,tg,tb,fun x xb=>((po p q).mp pq).2.2 x (bp x xb)⟩
  · rintro p q ⟨pp,t,b,tg,tb,bp⟩ ⟨qq,u,c,ug,uc,cq⟩
    obtain ⟨v,vg,vt,vu⟩ := gen.directed t u tg ug
    obtain ⟨r,rP,vr⟩ := kf.2.2 v (gen.proper v vg).1
    have rb := (refl v t r b vr tb).mp ((qo v t).mp vt).2.2
    have rc := (refl v u r c vr uc).mp ((qo v u).mp vu).2.2
    exact ⟨r,⟨rP,v,r,vg,vr,fun _ h=>h⟩,
      (po r p).mpr ⟨rP,pp,fun x xr=>bp x (rb x xr)⟩,(po r q).mpr ⟨rP,qq,fun x xr=>cq x (rc x xr)⟩⟩
  · rintro p ⟨pp,t,b,tg,tb,bp⟩ D d
    obtainₛ E',er' := ⟪v ∈ Q | ∃ q ∈ D,q ∈ P ∧ ∃ r,rd_entry0_sat_l(v,r,k) ∧ r ⊆ q⟫
    have dd' : Dense_d M Q N Q (fun v=>M.mem v E') t := by
      intro u ut
      obtain ⟨r,rP,ur⟩ := kf.2.2 u ut.1
      have rb := (refl u t r b ur tb).mp ((qo u t).mp ut.2.2).2.2
      have rp := (po r p).mpr ⟨rP,pp,fun x xr=>bp x (rb x xr)⟩
      obtain ⟨q,qr,qd⟩ := d r ⟨rP,fun e=>KP.mem_irrefl_d K P (e ▸ rP),rp⟩
      obtain ⟨v,s,vQ,vs,sq⟩ := dense q qr.1
      have sr := fun x xs=>((po q r).mp qr.2.2).2.2 x (sq x xs)
      have vu := (qo v u).mpr ⟨vQ,ut.1,(refl v u s r vs ur).mpr sr⟩
      exact ⟨v,⟨vQ,fun e=>KP.mem_irrefl_d K Q (e ▸ vQ),vu⟩,(er' v).mpr ⟨vQ,q,qd,qr.1,s,vs,sq⟩⟩
    obtain ⟨v,vg,ve⟩ := gen.meets t tg E' dd'
    obtain ⟨_,q,qd,qP,s,vs,sq⟩ := (er' v).mp ve
    exact ⟨q,⟨qP,v,s,vg,vs,sq⟩,qd⟩

variable {E : Structure.{0}} (ZE : E.Models ZF)
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
local_alias "KE" => ZF.modelsKP ZE

include Z ZE in
/-- The transferred filter itself is a true set in the actual common
forcing extension, and its ground membership is exact. -/
theorem vp_actual_generic_image (e : FullMap M E) {P L Q N k : M.Domain} {G : E.Domain}
    (po : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (qo : ∀ p q,Rd_entry_d p q N ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    (kf : M.IsSetFunctionFromTo J k Q P)
    (refl : ∀ t u p q,Rd_entry_d t p k → Rd_entry_d u q k →
      (M.MemberSubset t u ↔ M.MemberSubset p q))
    (dense : ∀ p,M.mem p P → ∃ t q,M.mem t Q ∧ Rd_entry_d t q k ∧ M.MemberSubset q p)
    (gsub : E.MemberSubset G (e.map Q))
    (gen : Generic_d M Q N Q (fun q=>E.mem (e.map q) G)) :
    ∃ H,E.MemberSubset H (e.map P) ∧
      (∀ p,E.mem (e.map p) H ↔ M.mem p P ∧ ∃ t b,E.mem (e.map t) G ∧ Rd_entry_d t b k ∧ M.MemberSubset b p) ∧
      Generic_d M P L P (fun p=>E.mem (e.map p) H) := by
  let P' := e.map P
  let k' := e.map k
  have ek := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full kf
  obtainₛ H,hr := ⟪p ∈ P' | ∃ t ∈ G,∃ b,rd_entry0_sat_l(t,b,k') ∧ b ⊆ p⟫
  have read p : E.mem (e.map p) H ↔ M.mem p P ∧ ∃ t b,E.mem (e.map t) G ∧ Rd_entry_d t b k ∧ M.MemberSubset b p := by
    refine (hr (e.map p)).trans ⟨?_,?_⟩
    · rintro ⟨pp,t,tg,b,tb,bp⟩
      obtain ⟨t0,tq,et⟩ := (e.full Q t).mp (gsub t tg)
      obtain ⟨b0,bp0,eb⟩ := (e.full P b).mp (ek.output_mem_of_pairMember tb)
      subst t
      subst b
      exact ⟨e.mem.mp pp,t0,b0,tg,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 t0 b0 k).mpr tb,
        (image_subset_iff_l e.map e.inj e.full).mp bp⟩
    · rintro ⟨pp,t,b,tg,tb,bp⟩
      exact ⟨e.mem.mpr pp,e.map t,tg,e.map b,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 t b k).mp tb,
        (image_subset_iff_l e.map e.inj e.full).mpr bp⟩
  have gen' := vp_generic_image Z po qo kf refl dense gen
  refine ⟨H,fun p ph=>((hr p).mp ph).1,read,?_⟩
  refine ⟨fun p ph=>gen'.proper p ((read p).mp ph),?_,?_,?_,?_⟩
  · obtain ⟨p,ph⟩ := gen'.inhabited
    exact ⟨p,(read p).mpr ph⟩
  · intro p q ph qq pq
    exact (read q).mpr (gen'.upward p q ((read p).mp ph) qq pq)
  · intro p q ph qh
    obtain ⟨r,rh,rp,rq⟩ := gen'.directed p q ((read p).mp ph) ((read q).mp qh)
    exact ⟨r,(read r).mpr rh,rp,rq⟩
  · intro p ph D d
    obtain ⟨q,qh,qd⟩ := gen'.meets p ((read p).mp ph) D d
    exact ⟨q,(read q).mpr qh,qd⟩

#print axioms vp_actual_generic_image
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
