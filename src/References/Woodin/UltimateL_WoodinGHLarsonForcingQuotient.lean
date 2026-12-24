import UltimateL_WoodinGHLarsonForcingShape

/-! Finite poset and dense-open laws for the actual atomic quotient.
The only existential is a strengthening in a dense row. It is chosen
at native ordinal addresses, not at arbitrary sets of a putative
full ultrapower. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1200000 in
include Z in
theorem gh_larson_quotient_forcing_shape
    {w T D U W V κ z H X q G L Good F pc bc oc hc : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U) (proper : FilterZF.Proper_d (ℳ:=M) U)
    (bounds : GhVarAddressBound (M:=M) D W V κ z)
    (ords : ∀ d Y, Rd_entry_d d Y V → M.IsOrdinal Y)
    (qdata : GhVarOrdinalAddress Z D U κ H X q)
    (fns : ∀ f, M.mem f H → Fn0_d D κ f)
    (admit : ∀ f, Fn0_d D κ f → GhVarAddressEvery (M:=M) D V f → M.mem f H)
    (atom : ∀ k, M.mem k w → ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
      (GhSliceGlobalRel (M:=M) G k a b ↔ GhVarAtomLarge (M:=M) U L k f g))
    (global : ∀ k a b, GhSliceGlobalRel (M:=M) G k a b → M.mem a X ∧ M.mem b X)
    (labels : GhLarsonAtomLabels Z w T F pc bc oc hc)
    (good : M.mem Good U)
    (loc : ∀ d, M.mem d Good → ∀ Y, Rd_entry_d d Y V →
      GhLarsonAtomicShape Y F pc bc oc hc (GhSliceLocalRel L d)) :
    GhLarsonAtomicShape X F pc bc oc hc (GhSliceGlobalRel G) := by
  have fn {f a} (fa : Rd_entry_d f a q) := fns f (qdata.function.input_mem_of_pairMember fa)
  have same {d a b f p} (fp : Rd_entry_d f p q) (da : Rd_entry_d d a f) (db : Rd_entry_d d b f) : a=b :=
    (fn0_function_l K (fn fp)).1.2 d a b da db
  have through {d} (dg : M.mem d Good) :
      ∃ Y, Rd_entry_d d Y V ∧ GhLarsonAtomicShape Y F pc bc oc hc (GhSliceLocalRel L d) := by
    obtain ⟨Y,_,dY⟩ := bounds.functions.2.1 d (base.bounds Good good d dg)
    exact ⟨Y,dY,loc d dg Y dY⟩
  have meet3 A B (au : M.mem A U) (bu : M.mem B U) :
      ∃ C, M.mem C U ∧ M.MemberSubset C A ∧ M.MemberSubset C B ∧ M.MemberSubset C Good := by
    obtain ⟨E,eu,ea,eb⟩ := base.meet A B au bu
    obtain ⟨C,cu,ce,cg⟩ := base.meet E Good eu good
    exact ⟨C,cu,fun _ h => ea _ (ce _ h),fun _ h => eb _ (ce _ h),cg⟩
  have readDiag {k f p} (kw : M.mem k w) (fp : Rd_entry_d f p q) (h : GhSliceGlobalRel G k p p) :
      ∃ A, M.mem A U ∧ ∀ d, M.mem d A → ∃ a, Rd_entry_d d a f ∧ GhSliceLocalRel L d k a a := by
    obtain ⟨A,au,ar⟩ := (atom k kw f f p p fp fp).mp h
    refine ⟨A,au,fun d da => ?_⟩
    obtain ⟨a,b,fa,fb,l⟩ := ar d da
    obtain rfl := same fp fa fb
    exact ⟨a,fa,l⟩
  have diag {k f p C} (kw : M.mem k w) (fp : Rd_entry_d f p q) (cu : M.mem C U)
      (h : ∀ d, M.mem d C → ∃ a, Rd_entry_d d a f ∧ GhSliceLocalRel L d k a a) :
      GhSliceGlobalRel G k p p := (atom k kw f f p p fp fp).mpr
    ⟨C,cu,fun d dc => by obtain ⟨a,da,aa⟩ := h d dc; exact ⟨a,a,da,da,aa⟩⟩
  refine ⟨global,gh_larson_quotient_atom_bounds Z base qdata fns atom global labels good (by
    intro d dg; obtain ⟨_,_,l⟩ := through dg; exact l.bounds),?_,?_,?_,?_,?_,?_,?_⟩
  · intro p pp
    obtain ⟨f,_,fp⟩ := qdata.onto p (global pc p p pp).1
    obtain ⟨A,au,ar⟩ := readDiag labels.pcMem fp pp
    obtain ⟨C,cu,ca,cg⟩ := base.meet A Good au good
    apply diag labels.ocMem fp cu
    intro d dc
    obtain ⟨a,da,h⟩ := ar d (ca d dc)
    obtain ⟨_,_,l⟩ := through (cg d dc)
    exact ⟨a,da,l.reflexive a h⟩
  · intro p r s pr rs
    obtain ⟨px,rx⟩ := global oc p r pr
    obtain ⟨f,_,fp⟩ := qdata.onto p px
    obtain ⟨g,_,gr⟩ := qdata.onto r rx
    obtain ⟨h,_,hs⟩ := qdata.onto s (global oc r s rs).2
    obtain ⟨A,au,ar⟩ := (atom oc labels.ocMem f g p r fp gr).mp pr
    obtain ⟨B,bu,br⟩ := (atom oc labels.ocMem g h r s gr hs).mp rs
    obtain ⟨C,cu,ca,cb,cg⟩ := meet3 A B au bu
    refine (atom oc labels.ocMem f h p s fp hs).mpr ⟨C,cu,fun d dc => ?_⟩
    obtain ⟨a,b,da,db,ab⟩ := ar d (ca d dc)
    obtain ⟨b',c,db',dc',bc⟩ := br d (cb d dc)
    obtain rfl := same gr db db'
    obtain ⟨_,_,l⟩ := through (cg d dc)
    exact ⟨a,c,da,dc',l.transitive a b c ab bc⟩
  · intro p r pr rp
    obtain ⟨px,rx⟩ := global oc p r pr
    obtain ⟨f,_,fp⟩ := qdata.onto p px
    obtain ⟨g,_,gr⟩ := qdata.onto r rx
    obtain ⟨A,au,ar⟩ := (atom oc labels.ocMem f g p r fp gr).mp pr
    obtain ⟨B,bu,br⟩ := (atom oc labels.ocMem g f r p gr fp).mp rp
    obtain ⟨C,cu,ca,cb,cg⟩ := meet3 A B au bu
    refine (qdata.read f g p r fp gr).1.mpr ⟨C,cu,fun d dc => ?_⟩
    obtain ⟨a,b,da,db,ab⟩ := ar d (ca d dc)
    obtain ⟨b',a',db',da',ba⟩ := br d (cb d dc)
    obtain rfl := same gr db db'
    obtain rfl := same fp da da'
    obtain ⟨_,_,l⟩ := through (cg d dc)
    obtain rfl := l.antisymm a b ab ba
    exact ⟨a,((fn fp).bound_l da).2,da,db⟩
  · intro i p ii pp
    obtain ⟨f,_,fi⟩ := qdata.onto i (global bc i i ii).1
    obtain ⟨g,_,gp⟩ := qdata.onto p (global pc p p pp).1
    obtain ⟨A,au,ar⟩ := readDiag labels.bcMem fi ii
    obtain ⟨B,bu,br⟩ := readDiag labels.pcMem gp pp
    obtain ⟨C,cu,ca,cb,cg⟩ := meet3 A B au bu
    obtainₛ Z0,z0 := ⟪D ∪ κ⟫
    obtainₛ R,rr,read := ⟪d,r ∈ Z0 | ∃ i p, rd_entry0_sat_l(d,i,f) ∧ rd_entry0_sat_l(d,p,g) ∧
      GhSliceLocalRel(L,d,hc,i,r) ∧ GhSliceLocalRel(L,d,oc,r,p)⟫ using J
    obtain ⟨h,hf,hc',hr⟩ := gh_var_witness_on_large Z base bounds ords (T:=R) cu (by
      intro d dc
      obtain ⟨a,da,aa⟩ := ar d (ca d dc)
      obtain ⟨b,db,bb⟩ := br d (cb d dc)
      obtain ⟨Y,dY,l⟩ := through (cg d dc)
      obtain ⟨r,ir,rp⟩ := l.dense a b aa bb
      have ry := (l.arena hc a r ir).2
      exact ⟨r,Y,dY,ry,(read d r).mpr ⟨(z0 d).mpr (.inl (base.bounds C cu d dc)),
        (z0 r).mpr (.inr (bounds.bound d Y dY r ry)),a,b,da,db,ir,rp⟩⟩)
    obtain ⟨r,_,hh⟩ := qdata.function.2.2 h (admit h hf hc')
    have common d (dc : M.mem d C) :
        ∃ a b v, Rd_entry_d d a f ∧ Rd_entry_d d b g ∧ Rd_entry_d d v h ∧
          GhSliceLocalRel L d hc a v ∧ GhSliceLocalRel L d oc v b := by
      obtain ⟨v,dv,⟨⟨_,_,_,rv⟩,_⟩⟩ := hr d dc
      obtain ⟨_,_,a,b,da,db,av,vb⟩ := (read d v).mp rv
      exact ⟨a,b,v,da,db,dv,av,vb⟩
    refine ⟨r,(atom hc labels.hcMem f h i r fi hh).mpr ⟨C,cu,fun d dc => ?_⟩,
      (atom oc labels.ocMem h g r p hh gp).mpr ⟨C,cu,fun d dc => ?_⟩⟩
    · obtain ⟨a,_,v,da,_,dv,av,_⟩ := common d dc
      exact ⟨a,v,da,dv,av⟩
    · obtain ⟨_,b,v,_,db,dv,_,vb⟩ := common d dc
      exact ⟨v,b,dv,db,vb⟩
  · intro i p r ip rp
    obtain ⟨ix,px⟩ := global hc i p ip
    obtain ⟨f,_,fi⟩ := qdata.onto i ix
    obtain ⟨g,_,gp⟩ := qdata.onto p px
    obtain ⟨h,_,hr⟩ := qdata.onto r (global oc r p rp).1
    obtain ⟨A,au,ar⟩ := (atom hc labels.hcMem f g i p fi gp).mp ip
    obtain ⟨B,bu,br⟩ := (atom oc labels.ocMem h g r p hr gp).mp rp
    obtain ⟨C,cu,ca,cb,cg⟩ := meet3 A B au bu
    refine (atom hc labels.hcMem f h i r fi hr).mpr ⟨C,cu,fun d dc => ?_⟩
    obtain ⟨a,b,da,db,ab⟩ := ar d (ca d dc)
    obtain ⟨c,b',dc',db',cb'⟩ := br d (cb d dc)
    obtain rfl := same gp db db'
    obtain ⟨_,_,l⟩ := through (cg d dc)
    exact ⟨a,c,da,dc',l.openRow a b c ab cb'⟩
  · intro n m k p r lab v rp
    have kw := (GhLarsonAtomLabels.digit_bounds Z labels lab).2.2
    obtain ⟨g,_,gp⟩ := qdata.onto p (global k p p v).1
    obtain ⟨h,_,hr⟩ := qdata.onto r (global oc r p rp).1
    obtain ⟨A,au,ar⟩ := readDiag kw gp v
    obtain ⟨B,bu,br⟩ := (atom oc labels.ocMem h g r p hr gp).mp rp
    obtain ⟨C,cu,ca,cb,cg⟩ := meet3 A B au bu
    apply diag kw hr cu
    intro d dc
    obtain ⟨b,db,bb⟩ := ar d (ca d dc)
    obtain ⟨c,b',dc',db',cb'⟩ := br d (cb d dc)
    obtain rfl := same gp db db'
    obtain ⟨_,_,l⟩ := through (cg d dc)
    exact ⟨c,dc',l.nameOpen n m k b c lab bb cb'⟩
  · intro n m m' k k' p lab lab' v v'
    have kw := (GhLarsonAtomLabels.digit_bounds Z labels lab).2.2
    have kw' := (GhLarsonAtomLabels.digit_bounds Z labels lab').2.2
    obtain ⟨f,_,fp⟩ := qdata.onto p (global k p p v).1
    obtain ⟨A,au,ar⟩ := readDiag kw fp v
    obtain ⟨B,bu,br⟩ := readDiag kw' fp v'
    obtain ⟨C,cu,ca,cb,cg⟩ := meet3 A B au bu
    obtain ⟨d,dc⟩ := proper C cu
    obtain ⟨a,da,aa⟩ := ar d (ca d dc)
    obtain ⟨b,db,bb⟩ := br d (cb d dc)
    obtain rfl := same fp da db
    obtain ⟨_,_,l⟩ := through (cg d dc)
    exact l.nameSingle n m m' k k' a lab lab' aa bb

#print axioms gh_larson_quotient_forcing_shape
end UltimateL.Intro.RankMarker
