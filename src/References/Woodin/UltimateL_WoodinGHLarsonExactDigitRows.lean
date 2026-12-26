import UltimateL_WoodinGHLarsonForcingQuotient
import UltimateL_WoodinGHLarsonCountableFibre

/-! For every natural n, all conditions that put some value at n
form exactly one indexed dense row. The reverse reading uses the
native countable completeness of the same S-cone measure. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonExactDigitRow / ghLarsonExactDigitRow_m (w B τ i C n) in M :=
  ⟪rd_entry0_sat_l(i,C,B) ∧ ∀ p, p ∈ C ↔ ∃ m ∈ w, GhLarsonNamePair(τ,p,n,m)⟫

set_predicate GhLarsonDigitAtom / ghLarsonDigitAtom_m (w F L d p n m) in M :=
  ⟪∃ k ∈ w, GhLarsonDigitLabel(F,n,m,k) ∧ GhSliceLocalRel(L,d,k,p,p)⟫

set_predicate GhLarsonExactDigitAtomRow / ghLarsonExactDigitAtomRow_m (w F L bc hc d i n) in M :=
  ⟪GhSliceLocalRel(L,d,bc,i,i) ∧
    ∀ p, GhSliceLocalRel(L,d,hc,i,p) ↔ ∃ m ∈ w, GhLarsonDigitAtom(w,F,L,d,p,n,m)⟫

theorem GhLarsonAtomLabels.digit_functional {w T F pc bc oc hc n m k h : M.Domain}
    (S : GhLarsonAtomLabels Z w T F pc bc oc hc)
    (x : GhLarsonDigitLabel F n m k) (y : GhLarsonDigitLabel F n m h) : k=h := by
  obtain ⟨t,tn,tk⟩ := x
  obtain ⟨u,un,uh⟩ := y
  obtain rfl := J.unique tn un
  exact (fn0_function_l K S.fn).1.2 t k h tk uh

theorem gh_larson_local_exact_atom_row
    {w T F pc bc oc hc L d A P Q B τ C i n : M.Domain}
    (S : GhLarsonAtomLabels Z w T F pc bc oc hc)
    (view : GhLarsonAtomicView w A P Q B τ pc bc oc hc F (GhSliceLocalRel L d))
    (typed : ∀ k u v, GhSliceLocalRel L d k u v → M.mem u A ∧ M.mem v A)
    (ia : M.mem i A) (nw : M.mem n w)
    (row : GhLarsonExactDigitRow w B τ i C n) :
    GhLarsonExactDigitAtomRow w F L bc hc d i n := by
  have sym := GhLarsonAtomLabels.ordinal_symbols Z S
  refine ⟨(view.denseIndex i ia).mp ⟨C,row.1⟩,fun p => ?_⟩
  constructor
  · intro hit
    have pa := (typed hc i p hit).2
    obtain ⟨m,mw,name⟩ := (row.2 p).mp ((view.row i p C ia pa row.1).mpr hit)
    obtain ⟨t,k,tp,kw,tk⟩ := sym.digit n m nw mw
    exact ⟨m,mw,k,kw,⟨t,tp,tk⟩,(view.value p n m t k pa nw mw tp tk).mp name⟩
  · rintro ⟨m,mw,k,_,lab,a⟩
    have pa := (typed k p p a).1
    obtain ⟨t,tp,tk⟩ := lab
    exact (view.row i p C ia pa row.1).mp ((row.2 p).mpr
      ⟨m,mw,(view.value p n m t k pa nw mw tp tk).mpr a⟩)

set_option maxHeartbeats 1400000 in
include Z in
theorem gh_larson_quotient_exact_digit_rows
    {w T D U W V κ z H X q G L Good F pc bc oc hc P I Q B τ W' : M.Domain}
    (hw : M.IsOmega w)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (bounds : GhVarAddressBound (M:=M) D W V κ z)
    (ords : ∀ d Y, Rd_entry_d d Y V → M.IsOrdinal Y)
    (qdata : GhVarOrdinalAddress Z D U κ H X q)
    (fns : ∀ f, M.mem f H → Fn0_d D κ f)
    (admit : ∀ f, Fn0_d D κ f → GhVarAddressEvery (M:=M) D V f → M.mem f H)
    (atom : ∀ k, M.mem k w → ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
      (GhSliceGlobalRel (M:=M) G k a b ↔ GhVarAtomLarge (M:=M) U L k f g))
    (S : GhLarsonAtomLabels Z w T F pc bc oc hc)
    (code : GhLarsonDecodedAtoms w X G F pc bc oc hc P I Q B τ W')
    (good : M.mem Good U)
    (localRows : ∀ d, M.mem d Good → ∀ n, M.mem n w → ∃ Y i, Rd_entry_d d Y V ∧ M.mem i Y ∧
      GhLarsonExactDigitAtomRow w F L bc hc d i n) :
    ∀ n, M.mem n w → ∃ i C, GhLarsonExactDigitRow w B τ i C n := by
  let base := ultra.1.base_l
  let sym := GhLarsonAtomLabels.ordinal_symbols Z S
  have fn {f a} (fa : Rd_entry_d f a q) := fns f (qdata.function.input_mem_of_pairMember fa)
  have same {d a b f p} (fp : Rd_entry_d f p q) (da : Rd_entry_d d a f) (db : Rd_entry_d d b f) : a=b :=
    (fn0_function_l K (fn fp)).1.2 d a b da db
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtainₛ Ww,ww := ⟪{w}⟫
  obtainₛ Vw,vw,vread := ⟪D ↦ w⟫ using J via ((ww w).mpr rfl)
  have wb : GhVarAddressBound (M:=M) D Ww Vw w o := by
    refine ⟨fn0_of_function_l K vw,ow,?_,?_⟩
    · intro d Y dY x xy
      have e := ((vread d Y).mp dY).2
      exact e ▸ xy
    · intro d Y dY
      have e := ((vread d Y).mp dY).2
      exact e.symm ▸ ow
  have wo : ∀ d Y, Rd_entry_d d Y Vw → M.IsOrdinal Y :=
    fun d Y dY => ((vread d Y).mp dY).2.symm ▸ hw.isOrdinal K
  obtainₛ Pow,pow := ⟪𝒫(D)⟫
  obtainₛ Z0,z0 := ⟪D ∪ κ⟫
  obtainₛ Z1,z1 := ⟪D ∪ w⟫
  intro n nw
  obtainₛ T0,tf,tr := ⟪d,j ∈ Z0 | GhLarsonExactDigitAtomRow(w,F,L,bc,hc,d,j,n)⟫ using J
  obtain ⟨f,ff,all,fw⟩ := gh_var_witness_on_large Z base bounds ords (T:=T0) good (by
    intro d dg
    obtain ⟨Y,i,dY,iy,l⟩ := localRows d dg n nw
    exact ⟨i,Y,dY,iy,(tr d i).mpr ⟨(z0 d).mpr (.inl (base.bounds Good good d dg)),
      (z0 i).mpr (.inr (bounds.bound d Y dY i iy)),l⟩⟩)
  obtain ⟨i,ix,fi⟩ := qdata.function.2.2 f (admit f ff all)
  have rows d (dg : M.mem d Good) : ∃ j, Rd_entry_d d j f ∧ GhLarsonExactDigitAtomRow w F L bc hc d j n := by
    obtain ⟨j,dj,⟨⟨_,_,_,jT⟩,_⟩⟩ := fw d dg
    exact ⟨j,dj,((tr d j).mp jT).2.2⟩
  have flg : GhSliceGlobalRel G bc i i := (atom bc sym.b f f i i fi fi).mpr
    ⟨Good,good,fun d dg => by obtain ⟨j,dj,h⟩ := rows d dg; exact ⟨j,j,dj,dj,h.1⟩⟩
  obtain ⟨C,ic⟩ := (code.dense_index ix).mpr flg
  have rr := ((code.row i C).mp ic).2
  refine ⟨i,C,ic,fun p => ⟨?_,?_⟩⟩
  · intro pC
    obtain ⟨px,ip⟩ := (rr p).mp pC
    obtain ⟨g,_,gp⟩ := qdata.onto p px
    obtain ⟨A,au,ar⟩ := (atom hc sym.r f g i p fi gp).mp ip
    obtain ⟨R,ru,ra,rg⟩ := base.meet A Good au good
    obtainₛ T1,tt,ttread := ⟪d,m ∈ Z1 | ∃ u, rd_entry0_sat_l(d,u,g) ∧ GhLarsonDigitAtom(w,F,L,d,u,n,m)⟫ using J
    obtain ⟨h,hf,_,wit⟩ := gh_var_witness_on_large Z base wb wo (T:=T1) ru (by
      intro d dr
      obtain ⟨j,p',dj,dp',jp⟩ := ar d (ra d dr)
      obtain ⟨j',dj',row⟩ := rows d (rg d dr)
      obtain rfl := same fi dj dj'
      obtain ⟨m,mw,tag⟩ := (row.2 p').mp jp
      exact ⟨m,w,(vread d w).mpr ⟨base.bounds R ru d dr,rfl⟩,mw,
        (ttread d m).mpr ⟨(z1 d).mpr (.inl (base.bounds R ru d dr)),(z1 m).mpr (.inr mw),p',dp',tag⟩⟩)
    obtain ⟨m,A',mw,au',asame⟩ := gh_larson_countable_fibre Z pow ultra cc (fn0_function_l K hf)
    obtain ⟨C',cu,cr,ca⟩ := base.meet R A' ru au'
    obtain ⟨t,k,tn,kw,tk⟩ := sym.digit n m nw mw
    have lk : GhLarsonDigitLabel F n m k := ⟨t,tn,tk⟩
    have tag : GhSliceGlobalRel G k p p := (atom k kw g g p p gp gp).mpr ⟨C',cu,fun d dc => by
      obtain ⟨m',dm',⟨⟨_,_,_,dmT⟩,_⟩⟩ := wit d (cr d dc)
      have eq := (fn0_function_l K hf).1.2 d m' m dm' ((asame d).mp (ca d dc)).2
      obtain ⟨_,_,u,du,k',_,lab,tag⟩ := (ttread d m).mp (eq ▸ dmT)
      have ek := GhLarsonAtomLabels.digit_functional Z S lab lk
      exact ⟨u,u,du,du,ek ▸ tag⟩⟩
    exact ⟨m,mw,(GhLarsonDecodedAtoms.read_digit Z code S.fn px nw mw tn tk).mpr tag⟩
  · rintro ⟨m,mw,name⟩
    have px := ((code.digit p n m).mp name).1
    obtain ⟨g,_,gp⟩ := qdata.onto p px
    obtain ⟨t,k,tn,kw,tk⟩ := sym.digit n m nw mw
    have lk : GhLarsonDigitLabel F n m k := ⟨t,tn,tk⟩
    have bit := (GhLarsonDecodedAtoms.read_digit Z code S.fn px nw mw tn tk).mp name
    obtain ⟨A,au,ar⟩ := (atom k kw g g p p gp gp).mp bit
    obtain ⟨C',cu,ca,cg⟩ := base.meet A Good au good
    refine (rr p).mpr ⟨px,(atom hc sym.r f g i p fi gp).mpr ⟨C',cu,fun d dc => ?_⟩⟩
    obtain ⟨u,v,du,dv,b⟩ := ar d (ca d dc)
    obtain ⟨j,dj,row⟩ := rows d (cg d dc)
    obtain rfl := same gp du dv
    exact ⟨j,u,dj,du,(row.2 u).mpr ⟨m,mw,k,kw,lk,b⟩⟩

include Z in
theorem gh_larson_generic_reads_real
    {w X P Q B τ G : M.Domain}
    (shape : GhLarsonForcingShape w X P Q B τ)
    (each : ∀ n, M.mem n w → ∃ i C, GhLarsonExactDigitRow w B τ i C n)
    (g : GhLarsonFilterOn P Q B X G) :
    ∃ x, Fn0_d w w x ∧ GhLarsonValueOn w τ G x := by
  obtainₛ (point) x,xf,xread := ⟪n ∈ w ↦ m ∈ w | ∃ p ∈ G, GhLarsonNamePair(τ,p,n,m)⟫ using J
  case value =>
    intro n nw
    obtain ⟨i,C,ic,row⟩ := each n nw
    obtain ⟨p,pg,pC⟩ := g.2.2.2.2.2 i (shape.index i C ic) C ic
    obtain ⟨m,mw,mp⟩ := (row p).mp pC
    refine ⟨m,mw,⟨p,pg,mp⟩,?_⟩
    rintro m' ⟨q,qg,mq⟩
    obtain ⟨r,_,rp,rq⟩ := g.2.2.2.2.1 p pg q qg
    exact shape.nameSingle r n m m' (shape.nameOpen p r n m mp rp) (shape.nameOpen q r n m' mq rq)
  exact ⟨x,fn0_of_function_l K xf,xread⟩

#print axioms gh_larson_local_exact_atom_row
#print axioms gh_larson_quotient_exact_digit_rows
#print axioms gh_larson_generic_reads_real
end UltimateL.Intro.RankMarker
