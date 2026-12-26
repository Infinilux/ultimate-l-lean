import UBDerivedActualCollapse
import YesMetaZFC.Model.Forcing.Collapse.AbsorptionProduct
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {W E : Structure.{0}} (CW : W.Models ZFC) (ZE : E.Models ZF)
local_alias "ZW" => ZFC.models_zf_l CW
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
set_option maxHeartbeats 3000000

include CW ZE in
/-- Factor an actual large collapse around a prescribed small generic
already present in that large extension. The small generic is kept
literally, not replaced by another isomorphic generic. A true
tail-collapse filter and the full common-image interpretation are
realized in the ambient E. -/
theorem vp_fixed_generic_absorption (j : FullMap W E)
    {ω κ α B L Q T z : W.Domain} {F H : E.Domain} {Hs : W.Domain→Prop}
    (largeO : Cond_order_d W B L B) (smallO : Cond_order_d W Q T z)
    (hw : W.IsOmega ω) (big : W.IsUncountableCardinal J ω κ)
    (low : W.mem α κ) (sz : W.CardinalLessOrEqual J Q α)
    (space : Fseq_space_d J ω κ B)
    (order : ∀ p q,Entry_d W p q L↔W.mem p B∧W.mem q B∧W.MemberSubset q p)
    (large : Generic_d W B L B (fun q=>E.mem (j.map q) F))
    (small : Generic_d W Q T z Hs) (hsr : ∀q,Hs q↔E.mem (j.map q) H)
    (hs : E.MemberSubset H (j.map Q))
    (r : FullMap (extension_l W ZW B L B (fun q=>E.mem (j.map q) F)) E)
    (rground : ∀ a y,Gval_d W B L B (fun q=>E.mem (j.map q) F) a y→r.map y=j.map a)
    (hin : ∃ y,r.map y=H) :
    let A := extension_l W ZW Q T z Hs
    let ZA := preserves_zf_l smallO ZW small
    let I := kp_pair_l (ZF.modelsKP ZA)
    let _ZB := preserves_zf_l largeO ZW large
    ∃ k : FullMap W A,∃ i : FullMap A E,
      (∀ a,i.map (k.map a)=j.map a)∧
      (∀ b,Hs b→∀ a t,Check_d W b a t→Qval_d W Q T z Hs t (k.map a))∧
      A.IsOmega (k.map ω)∧A.IsUncountableCardinal I (k.map ω) (k.map κ)∧
      ∃ P U : A.Domain,∃ G : E.Domain,
        Fseq_space_d I (k.map ω) (k.map κ) P∧
        (∀ p q,Entry_d A p q U↔A.mem p P∧A.mem q P∧A.MemberSubset q p)∧
        E.MemberSubset G (i.map P)∧
        ∃ (_ : Cond_order_d A P U P) (_ : Generic_d A P U P (fun q=>E.mem (i.map q) G)),
          ∃ f : FullMap (extension_l A ZA P U P (fun q=>E.mem (i.map q) G)) E,
            (∀ a y,Gval_d A P U P (fun q=>E.mem (i.map q) G) a y→f.map y=i.map a)∧
            ∀ x : (extension_l W ZW B L B (fun q=>E.mem (j.map q) F)).Domain,
              ∃ y,f.map y=r.map x := by
  -- Keep the existing public parameter for compatibility.
  have _ := ZE
  let B' := extension_l W ZW B L B (fun q=>E.mem (j.map q) F)
  obtain ⟨b,bF⟩ := large.inhabited
  obtain ⟨k₀,checks,kfull,kinj⟩ := check_map_l largeO ZW large bF
  have align a : r.map (k₀ a)=j.map a := rground a (k₀ a)
    ((gval_check_map_l largeO ZW large bF k₀ checks a (k₀ a)).mpr rfl)
  obtain ⟨Y,yH⟩ := hin
  have read q : B'.mem (k₀ q) Y ↔ E.mem (j.map q) H := by
    exact r.mem.symm.trans (show E.mem (r.map (k₀ q)) (r.map Y) ↔
      E.mem (j.map q) H from align q ▸ yH ▸ Iff.rfl)
  have hs' : B'.MemberSubset Y (k₀ Q) := fun p py=>r.mem.mp
    ((align Q).symm ▸ hs (r.map p) (yH ▸ r.mem.mpr py))
  have eq : Hs = fun q=>B'.mem (k₀ q) Y := funext fun q=>propext ((hsr q).trans (read q).symm)
  subst Hs
  intro A ZA I ZB
  have result := small_absorption_value_l CW largeO smallO hw big low space order sz large bF
    k₀ kinj kfull checks Y small hs'
  obtain ⟨c,hc,k,ki,kfull,kchecks,omega,card,P,U,G,sp,or',OP,gen,i,ii,ifull,ig,D,pow,g,gr,gset,f,fmem,fi,fs,ground,names⟩ := result
  let kk : FullMap W A := ⟨k,ki,kfull⟩
  let ii' : FullMap A B' := ⟨i,ii,ifull⟩
  let iE : FullMap A E := ⟨r.map ∘ i,r.inj.comp ii,fun a y=>⟨fun h=>by
    obtain ⟨p,pa,rfl⟩ := (r.full (i a) y).mp h
    obtain ⟨q,qa,rfl⟩ := (ifull a p).mp pa
    exact ⟨q,qa,rfl⟩,
    fun ⟨p,pa,eq⟩=>eq ▸ (r.full (i a) _).mpr ⟨i p,(ifull a (i p)).mpr ⟨p,pa,rfl⟩,rfl⟩⟩⟩
  have gg p : E.mem (iE.map p) (r.map g)↔G p := by
    exact r.mem.trans ⟨fun h=>by
      obtain ⟨q,gq,iq⟩ := (gr (i p)).mp h
      exact ii iq ▸ gq,fun h=>(gr (i p)).mpr ⟨p,h,rfl⟩⟩
  have gsub : E.MemberSubset (r.map g) (iE.map P) := by
    intro x xg
    obtain ⟨q,qg,rfl⟩ := (r.full g x).mp xg
    exact r.mem.mpr (gset.proper q qg).1
  refine ⟨kk,iE,fun a=>(congrArg r.map (ig a)).trans (align a),fun b hb=>check_map_change_l smallO ZW small hc hb k kchecks,omega,card,P,U,r.map g,sp,or',gsub,?_⟩
  have eg : (fun q=>E.mem (iE.map q) (r.map g))=G := funext fun q=>propext (gg q)
  rw [eg]
  let C := extension_l A ZA P U P G
  have ffull (a : C.Domain) (y : B'.Domain) : B'.mem y (f a) ↔ ∃ q,C.mem q a∧f q=y := by
    obtain ⟨q,rfl⟩ := fs y
    exact (fmem q a).symm.trans ⟨fun h=>⟨q,h,rfl⟩,fun ⟨u,ua,eq⟩=>fi eq ▸ ua⟩
  let fe : FullMap C E := ⟨r.map ∘ f,r.inj.comp fi,by
    intro a y
    constructor
    · intro h
      obtain ⟨t,ta,rfl⟩ := (r.full (f a) y).mp h
      obtain ⟨q,qa,rfl⟩ := (ffull a t).mp ta
      exact ⟨q,qa,rfl⟩
    · rintro ⟨q,qa,rfl⟩
      exact r.mem.mpr ((fmem q a).mp qa)⟩
  exact ⟨OP,gen,fe,fun a y ay=>congrArg r.map (((ground a y).mp ay).symm),
    fun x=>by obtain ⟨y,eq⟩ := fs x; exact ⟨y,congrArg r.map eq⟩⟩

#print axioms vp_fixed_generic_absorption
end UltimateL.HODSeat.RelativeDegree.Vopenka
