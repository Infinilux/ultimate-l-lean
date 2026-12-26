import UltimateL_Intro_Shift
import YesMetaZFC.Model.SetTheory.EM.FormulaColoring
import YesMetaZFC.Model.SetTheory.Internal.Countable
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.FiniteSequenceLift
import YesMetaZFC.SetTheory.Descriptive.Coding.RealSequence

/-! A native real reader for the whole task space, independent of Δ.
The first digit specifies the formula/arity header and the remaining
real codes a finite list of actual names via the same native chart. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Intro.Wadge
variable {N : Structure.{0}} (W : N.Models ZF)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 3400000 in
theorem native_marked_query_catalog {w R κ c X B u C Q S P T J A F g : N.Domain}
    (real : Baire_d I w R) (gf : N.IsSetFunctionFromTo I g R B) (onto : N.IsSetSurjectiveOnto I g R B)
    (fam : Mc_family_d K w κ c X B u C Q S P T J A F) :
    ∃ G, (∀ b j, Rd_entry_d (M:=N) b j G → N.mem b R ∧ N.mem j J) ∧
      ∀ j, N.mem j J → ∃ b, N.mem b R ∧ ∀ j', Rd_entry_d (M:=N) b j' G ↔ j'=j := by
  obtain ⟨f,ff⟩ := scode_countable_l I W real.1 fam.codes
  obtainₛ iW,id := ⟪idₛ(w)⟫ using I
  have wi : N.IsInfiniteCardinal I w w := ⟨ZF.omega_cardinal_l I W real.1,⟨iW,id.1⟩⟩
  obtain ⟨num,hf⟩ := ZF.infinite_product_l I W real.1 wi ⟨f,ff⟩ ⟨iW,id.1⟩ fam.labels
  obtain ⟨o,zero,ow⟩ := real.1.1.1
  obtainₛ Z,all := ⟪R ∪ J⟫
  letₛ G := ⟪b,j ∈ Z | b ∈ R ∧ j ∈ J ∧ ∃ hdr p k m, ∃ t ∈ R, ∃ q,
    kpair0_sat_l(j,hdr,p) ∧ rd_entry0_sat_l(hdr,k,num) ∧ rd_entry0_sat_l(o,k,b) ∧
    Shift(w,b,t) ∧ fn0_sat_l(m,R,q) ∧ fn0_sat_l(m,B,p) ∧ Rs_code_d(w,q,t) ∧
    (∀ i r x, rd_entry0_sat_l(i,r,q) → rd_entry0_sat_l(i,x,p) → rd_entry0_sat_l(r,x,g))⟫ using I with _rel, read
  refine ⟨G,fun b j edge => ⟨((read b j).mp edge).2.2.1,((read b j).mp edge).2.2.2.1⟩,?_⟩
  intro j jj
  obtain ⟨hdr,hT,p,pQ,jp⟩ := (fam.domain j).mp jj
  obtain ⟨m,mw,pf⟩ := (fam.params p).mp pQ
  obtain ⟨q,qf,lift⟩ := ZF.fseq_lift_l I W real.1 onto mw pf
  obtain ⟨t,tr,_,code⟩ := rs_pack_exists_l W real mw qf
  obtain ⟨k,kw,hk⟩ := hf.1.2.2 hdr hT
  obtain ⟨b,br,bk,bt⟩ := prepend_real W real zero kw tr
  refine ⟨b,br,fun j' => ⟨?_,?_⟩⟩
  · intro edge
    obtain ⟨_,_,_,_,hdr',p',k',m',t',tr',q',jp',hk',bk',bt',qff',pff',code',lift'⟩ := (read b j').mp edge
    obtain rfl := ((real.2 b).mp br).1.2 o k k' bk bk'
    obtain rfl := hf.2 hdr hdr' k hk hk'
    obtain rfl := shift_unique W real tr tr' bt bt'
    have qf' := fn0_function_l K qff'
    have pf' := fn0_function_l K pff'
    obtain rfl := rs_code_unique_l W real qf qf' code code'
    obtain rfl := qf.2.1.eq W.1 qf'.2.1
    have eq : p=p' := pf.1.1.eq_of_pairMember_iff W.1 pf'.1.1 (fun i x => ⟨by
      intro ix
      have im := pf.input_mem_of_pairMember ix
      obtain ⟨r,_,ir⟩ := qf.2.2 i im
      obtain ⟨y,_,iy⟩ := pf'.2.2 i im
      exact (gf.1.2 r x y (lift i r x ir ix) (lift' i r y ir iy)).symm ▸ iy, by
      intro ix
      have im := pf'.input_mem_of_pairMember ix
      obtain ⟨r,_,ir⟩ := qf.2.2 i im
      obtain ⟨y,_,iy⟩ := pf.2.2 i im
      exact (gf.1.2 r x y (lift' i r x ir ix) (lift i r y ir iy)).symm ▸ iy⟩)
    subst p'
    exact kpair_unique_l N W.1 jp' jp
  · intro eq
    subst j'
    exact (read b j).mpr ⟨(all b).mpr (.inl br),(all j).mpr (.inr jj),br,jj,hdr,p,k,m,t,tr,q,jp,hk,bk,bt,
      fn0_of_function_l K qf,fn0_of_function_l K pf,code,lift⟩
#print axioms native_marked_query_catalog
end UltimateL.Intro.RankMarker.SteelCaseTwo
