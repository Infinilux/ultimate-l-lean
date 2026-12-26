import UltimateL_WoodinGHLarsonQuotientPoint
import UltimateL_WoodinGHLarsonRelationalSound

/-! Forward coverage of one point in the real address quotient. Local
point memberships are taken only on a single actual large set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhLarsonCoordinatePoint
    (w V L T x d Pcode Bcode Ocode Rcode Digit : M.Domain) : Prop where
  some : ∃ Y p, Rd_entry_d d Y V ∧ M.mem p Y ∧ Rd_entry_d d p T
  isCondition : ∀ p, Rd_entry_d d p T → GhSliceLocalRel (M:=M) L d Pcode p p
  upward : ∀ p q, Rd_entry_d d p T → GhSliceLocalRel (M:=M) L d Ocode p q → Rd_entry_d d q T
  common : ∀ p q, Rd_entry_d d p T → Rd_entry_d d q T →
    ∃ Y r, Rd_entry_d d Y V ∧ M.mem r Y ∧ Rd_entry_d d r T ∧
      GhSliceLocalRel (M:=M) L d Ocode r p ∧ GhSliceLocalRel (M:=M) L d Ocode r q
  hit : ∀ i, GhSliceLocalRel (M:=M) L d Bcode i i →
    ∃ Y p, Rd_entry_d d Y V ∧ M.mem p Y ∧ Rd_entry_d d p T ∧ GhSliceLocalRel (M:=M) L d Rcode i p
  digitWitness : ∀ i a t k, KPair_d M t i a → Rd_entry_d t k Digit → Rd_entry_d i a x →
    ∃ Y p, Rd_entry_d d Y V ∧ M.mem p Y ∧ Rd_entry_d d p T ∧ GhSliceLocalRel (M:=M) L d k p p
  digitSound : ∀ p i a t k, KPair_d M t i a → Rd_entry_d t k Digit →
    Rd_entry_d d p T → GhSliceLocalRel (M:=M) L d k p p → Rd_entry_d i a x

include Z in
theorem gh_larson_quotient_point_filter
    {w D U W V κ z H X q G L Good T x P Q B τ Pcode Bcode Ocode Rcode Digit : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U) (proper : FilterZF.Proper_d (ℳ:=M) U)
    (bounds : GhVarAddressBound (M:=M) D W V κ z)
    (ord : ∀ d Y, Rd_entry_d d Y V → M.IsOrdinal Y)
    (qdata : GhVarOrdinalAddress Z D U κ H X q)
    (reps : ∀ f, M.mem f H → Fn0_d D κ f)
    (admit : ∀ f, Fn0_d D κ f → GhVarAddressEvery (M:=M) D V f → M.mem f H)
    (atom : ∀ k, M.mem k w → ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
      (GhSliceGlobalRel (M:=M) G k a b ↔ GhVarAtomLarge (M:=M) U L k f g))
    (sym : GhLarsonOrdinalSymbols (M:=M) w Pcode Bcode Ocode Rcode Digit)
    (view : GhLarsonAtomicView (M:=M) w X P Q B τ Pcode Bcode Ocode Rcode Digit
      (GhSliceGlobalRel (M:=M) G))
    (good : M.mem Good U) (real : Fn0_d w w x)
    (loc : ∀ d, M.mem d Good → GhLarsonCoordinatePoint (M:=M) w V L T x d Pcode Bcode Ocode Rcode Digit) :
    ∃ F, GhLarsonFilterOn P Q B X F ∧ GhLarsonValueOn w τ F x := by
  obtain ⟨F,fP,read⟩ := gh_larson_quotient_point_exists Z (T:=T) (P:=P) base qdata reps
  have rf {f a} (fa : Rd_entry_d f a q) : Fn0_d D κ f :=
    reps f (qdata.function.input_mem_of_pairMember fa)
  have fromPoint {a f C} (fa : Rd_entry_d f a q) (cu : M.mem C U)
      (cg : M.MemberSubset C Good)
      (hit : ∀ d, M.mem d C → ∃ p, Rd_entry_d d p f ∧ Rd_entry_d d p T) : M.mem a F := by
    have ax := qdata.function.output_mem_of_pairMember fa
    have pa := (atom Pcode sym.p f f a a fa fa).mpr ⟨C,cu,fun d dc => by
      obtain ⟨p,dp,pt⟩ := hit d dc
      exact ⟨p,p,dp,dp,(loc d (cg d dc)).isCondition p pt⟩⟩
    exact (read f a fa).mpr ⟨(view.condition a ax).mpr pa,C,cu,hit⟩
  obtainₛ C0,un := ⟪D ∪ κ⟫
  have inD {d} (dd : M.mem d D) := (un d).mpr (.inl dd)
  have inK {p} (pk : M.mem p κ) := (un p).mpr (.inr pk)
  have choose {C R} (cu : M.mem C U) (ex : ∀ d, M.mem d C → ∃ p, GhVarWitness (M:=M) V R d p) :=
    gh_var_witness_on_large Z base bounds ord cu ex
  refine ⟨F,⟨fP,fun a af => view.condSubset a (fP a af),?_,?_,?_,?_⟩,?_⟩
  · obtain ⟨f,ff,fc,hit⟩ := choose good (R:=T) (fun d dg => by
      obtain ⟨Y,p,dY,py,pt⟩ := (loc d dg).some
      exact ⟨p,Y,dY,py,pt⟩)
    obtain ⟨a,_,fa⟩ := qdata.function.2.2 f (admit f ff fc)
    exact ⟨a,fromPoint fa good (fun _ h => h) (fun d dg => by
      obtain ⟨p,dp,⟨⟨_,_,_,pt⟩,_⟩⟩ := hit d dg
      exact ⟨p,dp,pt⟩)⟩
  · intro a af b bp bx ab
    obtain ⟨f,_,fa⟩ := qdata.onto a (view.condSubset a (fP a af))
    obtain ⟨g,_,gb⟩ := qdata.onto b bx
    obtain ⟨A,au,at'⟩ := ((read f a fa).mp af).2
    obtain ⟨B',bu,br⟩ := (atom Ocode sym.o f g a b fa gb).mp ((view.order a b (view.condSubset a (fP a af)) bx).mp ab)
    obtain ⟨C,cu,ca,cb⟩ := base.meet A B' au bu
    obtain ⟨I,iu,ic,ig⟩ := base.meet C Good cu good
    exact fromPoint gb iu ig (fun d di => by
      obtain ⟨p,dp,pt⟩ := at' d (ca d (ic d di))
      obtain ⟨p',q,dp',dq,pq⟩ := br d (cb d (ic d di))
      obtain rfl := (fn0_function_l K (rf fa)).1.2 d p p' dp dp'
      exact ⟨q,dq,(loc d (ig d di)).upward p q pt pq⟩)
  · intro a af b bf
    have ax := view.condSubset a (fP a af)
    have bx := view.condSubset b (fP b bf)
    obtain ⟨f,_,fa⟩ := qdata.onto a ax
    obtain ⟨g,_,gb⟩ := qdata.onto b bx
    obtain ⟨A,au,ar⟩ := ((read f a fa).mp af).2
    obtain ⟨B',bu,br⟩ := ((read g b gb).mp bf).2
    obtain ⟨C,cu,ca,cb⟩ := base.meet A B' au bu
    obtain ⟨I,iu,ic,ig⟩ := base.meet C Good cu good
    obtainₛ R,_rs,rr := ⟪d,r ∈ C0 | rd_entry0_sat_l(d,r,T) ∧ ∃ p q,
      rd_entry0_sat_l(d,p,f) ∧ rd_entry0_sat_l(d,q,g) ∧
      GhSliceLocalRel(L,d,Ocode,r,p) ∧ GhSliceLocalRel(L,d,Ocode,r,q)⟫ using J
    obtain ⟨h,hf,hc,wit⟩ := choose iu (R:=R) (fun d di => by
      obtain ⟨p,dp,pt⟩ := ar d (ca d (ic d di))
      obtain ⟨q',dq,qt⟩ := br d (cb d (ic d di))
      obtain ⟨Y,r,dY,ry,rt,rp,rq⟩ := (loc d (ig d di)).common p q' pt qt
      exact ⟨r,Y,dY,ry,(rr d r).mpr ⟨inD (base.bounds I iu d di),
        inK (bounds.bound d Y dY r ry),rt,p,q',dp,dq,rp,rq⟩⟩)
    obtain ⟨c,cx,hc'⟩ := qdata.function.2.2 h (admit h hf hc)
    have all d (di : M.mem d I) : ∃ r p q', Rd_entry_d d r h ∧ Rd_entry_d d r T ∧
        Rd_entry_d d p f ∧ Rd_entry_d d q' g ∧
        GhSliceLocalRel (M:=M) L d Ocode r p ∧ GhSliceLocalRel (M:=M) L d Ocode r q' := by
      obtain ⟨r,dr,⟨⟨_,_,_,dR⟩,_⟩⟩ := wit d di
      obtain ⟨_,_,rt,p,q',dp,dq,rp,rq⟩ := (rr d r).mp dR
      exact ⟨r,p,q',dr,rt,dp,dq,rp,rq⟩
    refine ⟨c,fromPoint hc' iu ig (fun d di => ?_),?_,?_⟩
    · obtain ⟨r,_,_,dr,rt,_,_,_,_⟩ := all d di
      exact ⟨r,dr,rt⟩
    · apply (view.order c a cx ax).mpr
      apply (atom Ocode sym.o h f c a hc' fa).mpr
      exact ⟨I,iu,fun d di => by
        obtain ⟨r,p,_,dr,_,dp,_,rp,_⟩ := all d di
        exact ⟨r,p,dr,dp,rp⟩⟩
    · apply (view.order c b cx bx).mpr
      apply (atom Ocode sym.o h g c b hc' gb).mpr
      exact ⟨I,iu,fun d di => by
        obtain ⟨r,_,p,dr,_,_,dp,_,rp⟩ := all d di
        exact ⟨r,p,dr,dp,rp⟩⟩
  · intro i ix C dd
    obtain ⟨f,_,fi⟩ := qdata.onto i ix
    obtain ⟨A,au,checked⟩ := (atom Bcode sym.b f f i i fi fi).mp
      ((view.denseIndex i ix).mp ⟨C,dd⟩)
    obtain ⟨I,iu,ia,ig⟩ := base.meet A Good au good
    obtainₛ R,_rs,rr := ⟪d,p ∈ C0 | rd_entry0_sat_l(d,p,T) ∧
      ∃ j, rd_entry0_sat_l(d,j,f) ∧ GhSliceLocalRel(L,d,Rcode,j,p)⟫ using J
    obtain ⟨h,hf,hc,wit⟩ := choose iu (R:=R) (fun d di => by
      obtain ⟨j,j',dj,dj',jd⟩ := checked d (ia d di)
      obtain rfl := (fn0_function_l K (rf fi)).1.2 d j j' dj dj'
      obtain ⟨Y,p,dY,py,pt,jp⟩ := (loc d (ig d di)).hit j jd
      exact ⟨p,Y,dY,py,(rr d p).mpr ⟨inD (base.bounds I iu d di),
        inK (bounds.bound d Y dY p py),pt,j,dj,jp⟩⟩)
    obtain ⟨c,cx,hc'⟩ := qdata.function.2.2 h (admit h hf hc)
    refine ⟨c,fromPoint hc' iu ig (fun d di => ?_), (view.row i c C ix cx dd).mpr ?_⟩
    · obtain ⟨p,dp,⟨⟨_,_,_,dr⟩,_⟩⟩ := wit d di
      exact ⟨p,dp,((rr d p).mp dr).2.2.1⟩
    · exact (atom Rcode sym.r f h i c fi hc').mpr ⟨I,iu,fun d di => by
        obtain ⟨p,dp,⟨⟨_,_,_,dr⟩,_⟩⟩ := wit d di
        obtain ⟨_,_,_,j,dj,jp⟩ := (rr d p).mp dr
        exact ⟨j,p,dj,dp,jp⟩⟩
  · intro i a
    constructor
    · intro xa
      obtain ⟨iw,aw⟩ := real.bound_l xa
      obtain ⟨t,k,tk,kw,kd⟩ := sym.digit i a iw aw
      obtainₛ R,_rs,rr := ⟪d,p ∈ C0 | rd_entry0_sat_l(d,p,T) ∧ GhSliceLocalRel(L,d,k,p,p)⟫ using J
      obtain ⟨h,hf,hc,wit⟩ := choose good (R:=R) (fun d dg => by
        obtain ⟨Y,p,dY,py,pt,tag⟩ := (loc d dg).digitWitness i a t k tk kd xa
        exact ⟨p,Y,dY,py,(rr d p).mpr ⟨inD (base.bounds Good good d dg),
          inK (bounds.bound d Y dY p py),pt,tag⟩⟩)
      obtain ⟨c,cx,hc'⟩ := qdata.function.2.2 h (admit h hf hc)
      refine ⟨iw,c,fromPoint hc' good (fun _ h => h) (fun d dg => ?_),
        (view.value c i a t k cx iw aw tk kd).mpr ?_⟩
      · obtain ⟨p,dp,⟨⟨_,_,_,dr⟩,_⟩⟩ := wit d dg
        exact ⟨p,dp,((rr d p).mp dr).2.2.1⟩
      · exact (atom k kw h h c c hc' hc').mpr ⟨Good,good,fun d dg => by
          obtain ⟨p,dp,⟨⟨_,_,_,dr⟩,_⟩⟩ := wit d dg
          exact ⟨p,p,dp,dp,((rr d p).mp dr).2.2.2⟩⟩
    · rintro ⟨iw,c,cf,da⟩
      have cx := view.condSubset c (fP c cf)
      have aw := (view.boundName c i a da).2
      obtain ⟨t,k,tk,kw,kd⟩ := sym.digit i a iw aw
      obtain ⟨h,_,hc'⟩ := qdata.onto c cx
      obtain ⟨A,au,ar⟩ := ((read h c hc').mp cf).2
      obtain ⟨B',bu,br⟩ := (atom k kw h h c c hc' hc').mp
        ((view.value c i a t k cx iw aw tk kd).mp da)
      obtain ⟨C,cu,ca,cb⟩ := base.meet A B' au bu
      obtain ⟨I,iu,ic,ig⟩ := base.meet C Good cu good
      obtain ⟨d,di⟩ := proper I iu
      obtain ⟨p,dp,pt⟩ := ar d (ca d (ic d di))
      obtain ⟨p',q',dp',dq',tag⟩ := br d (cb d (ic d di))
      obtain rfl := (fn0_function_l K (rf hc')).1.2 d p p' dp dp'
      obtain rfl := (fn0_function_l K (rf hc')).1.2 d p q' dp dq'
      exact (loc d (ig d di)).digitSound p i a t k tk kd pt tag

#print axioms gh_larson_quotient_point_filter
end UltimateL.Intro.RankMarker
