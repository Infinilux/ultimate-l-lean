import UltimateL_WoodinGHConeComplete
import UltimateL_Woodin44ConeRankOrder
import YesMetaZFC.Model.Forcing.Ground.TreeShift
import YesMetaZFC.SetTheory.InnerModel.Relative.SeedAbsoluteness
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Model

/-! The cone index can be the already-formalized fine hull measure,
provided its generating operation is explicitly computable inside
each L[p,d]. We use finite-prefix digit certificates, not arbitrary
closed graphs or a supposed absoluteness of all continuous maps. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative
open Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Sealing UltimateL.Intro.Wadge
open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "Kp" => ZF.models_kpi_l Z

set_predicate GhCjDigit / ghCjDigit_m (w T U V E o c x i a) in M :=
  ⟪∃ s ∈ T, ∃ p ∈ U, ∃ q ∈ V, ∃ k ∈ w, s ⊆ x ∧
    kpair0_sat_l(p,i,a) ∧ kpair0_sat_l(q,s,p) ∧
    rd_entry0_sat_l(q,k,E) ∧ rd_entry0_sat_l(k,o,c)⟫

theorem ghCjDigit_delta {n} (w T U V E o c x i a : Term n) :
    (ghCjDigit_m w T U V E o c x i a).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (.atom ..)
    (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))))

set_predicate GhCjEval / ghCjEval_m (w T U V E o c x y) in M :=
  ⟪∀ i ∈ w, ∀ a ∈ w, rd_entry0_sat_l(i,a,y) ↔ GhCjDigit(w,T,U,V,E,o,c,x,i,a)⟫

structure GhCjNumbering (w T U V E : M.Domain) : Prop where
  finite : Fseq_space_d J w w T
  two : M.IsCartesianProduct J U w w
  three : M.IsCartesianProduct J V T U
  index : M.IsSetInjectionFromTo J E V w

set_predicate GhCjGoodPrefix / ghCjGoodPrefix_m (w R T U V f q) in M :=
  ⟪∃ s ∈ T, ∃ p ∈ U, ∃ i ∈ w, ∃ a ∈ w,
    kpair0_sat_l(q,s,p) ∧ kpair0_sat_l(p,i,a) ∧
    ∀ x ∈ R, ∀ y ∈ R, s ⊆ x → rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(i,a,y)⟫

theorem gh_cj_response_code {w R T U V E o : M.Domain}
    (real : Baire_d J w R) (basis : GhCjNumbering Z w T U V E)
    (oz : ∀ x, ¬ M.mem x o) (ow : M.mem o w)
    {f : M.Domain} (map : Map (M:=M) w R f) :
    ∃ c, M.mem c R ∧ ∀ x y, M.mem x R → M.mem y R →
      (GhCjEval w T U V E o c x y ↔ Rd_entry_d x y f) := by
  obtain ⟨one,so,onew⟩ := real.1.1.2 o ow
  have ne : o ≠ one := fun h => oz o (h.symm ▸ so.predecessor_mem)
  let ff := fn0_function_l K map.1
  obtainₛ (point) c,cf,read := ⟪k ∈ w ↦ d ∈ w |
    (GhEqual(d,o) ∧ ∃ q ∈ V, rd_entry0_sat_l(q,k,E) ∧ GhCjGoodPrefix(w,R,T,U,V,f,q)) ∨
    (GhEqual(d,one) ∧ ¬ ∃ q ∈ V, rd_entry0_sat_l(q,k,E) ∧ GhCjGoodPrefix(w,R,T,U,V,f,q))⟫ using J
  case value =>
    intro k kw
    by_cases h : ∃ q, M.mem q V ∧ Rd_entry_d q k E ∧ GhCjGoodPrefix w R T U V f q
    · exact ⟨o,ow,.inl ⟨rfl,h⟩,by rintro d (⟨rfl,_⟩|⟨_,no⟩); exact rfl; exact (no h).elim⟩
    · exact ⟨one,onew,.inr ⟨rfl,h⟩,by rintro d (⟨_,yes⟩|⟨rfl,_⟩); exact (h yes).elim; exact rfl⟩
  have label k (kw : M.mem k w) : Rd_entry_d k o c ↔ ∃ q, M.mem q V ∧
      Rd_entry_d q k E ∧ GhCjGoodPrefix w R T U V f q := by
    constructor
    · intro h
      exact (((read k o).mp h).2.resolve_right (fun t => ne t.1)).2
    · exact fun h => (read k o).mpr ⟨kw,.inl ⟨rfl,h⟩⟩
  refine ⟨c,(real.2 c).mpr cf,fun x y xr yr => ?_⟩
  have forward (y : M.Domain) (yr : M.mem y R) (xy : Rd_entry_d x y f) : GhCjEval w T U V E o c x y := by
    intro i iw a aw
    constructor
    · intro ia
      obtain ⟨n,ni,nw⟩ := real.1.1.2 i iw
      obtain ⟨r,rf,rr,_⟩ := ds_prefix_l J Z real.1 ((real.2 y).mp yr) nw
      have subr := (ds_restrict_iff_l J rf ((real.2 y).mp yr).1).mp rr
      let cont := (gh_continuous_iff_prefix_map Z real basis.finite).mpr map
      obtain ⟨s,sT,sx,ok⟩ := cont.2 x y r xy ((basis.finite r).mpr ⟨n,nw,rf⟩) subr
      obtain ⟨p,hp⟩ := J.total i a
      obtain ⟨q,hq⟩ := J.total s p
      have pu := (basis.two p).mpr ⟨i,iw,a,aw,hp⟩
      have qv := (basis.three q).mpr ⟨s,sT,p,pu,hq⟩
      obtain ⟨k,kw,qk⟩ := basis.index.1.2.2 q qv
      have test : GhCjGoodPrefix w R T U V f q := by
        refine ⟨s,sT,p,pu,i,iw,a,aw,hq,hp,fun u ur v vr su uv => ?_⟩
        obtain ⟨b,_,ib⟩ := rf.2.2 i ni.predecessor_mem
        have eq := ((real.2 y).mp yr).1.2 i a b ia
          (⟨_,ib.choose_spec.1,subr _ ib.choose_spec.2⟩ : Rd_entry_d i b y)
        exact eq.symm ▸ (show Rd_entry_d i b v from ⟨_,ib.choose_spec.1,ok u v uv su _ ib.choose_spec.2⟩)
      exact ⟨s,sT,p,pu,q,qv,k,kw,sx,hp,hq,qk,(label k kw).mpr ⟨q,qv,qk,test⟩⟩
    · rintro ⟨s,sT,p,pu,q,qv,k,kw,sx,hp,hq,qk,kc⟩
      obtain ⟨q',_,q'k,s',_,p',_,i',_,a',_,hq',hp',test⟩ := (label k kw).mp kc
      obtain rfl := basis.index.2 q q' k qk q'k
      obtain ⟨rfl,rfl⟩ := J.injective hq hq'
      obtain ⟨rfl,rfl⟩ := J.injective hp hp'
      exact test x xr y yr sx xy
  constructor
  · intro eval
    obtain ⟨y',yr',xy⟩ := ff.2.2 x xr
    have eval' := forward y' yr' xy
    have same : y=y' := by
      apply Fn0_d.ext_l Z.1 (fn0_of_function_l K ((real.2 y).mp yr))
        (fn0_of_function_l K ((real.2 y').mp yr'))
      intro i iw
      obtain ⟨a,aw,ia⟩ := ((real.2 y).mp yr).2.2 i iw
      exact ⟨a,ia,(eval' i iw a aw).mpr ((eval i iw a aw).mp ia)⟩
    exact same.symm ▸ xy
  · exact forward y yr

/-- Constructible numerical parameters, including the finite-word
numbering and the pairing used for unpacking real sequences. -/
theorem gh_cj_constructible_numbering {w R : M.Domain} (real : Baire_d J w R) :
    ∃ T U V E N, GhCjNumbering Z w T U V E ∧ Npair_d J w N ∧
      L_d T ∧ L_d U ∧ L_d V ∧ L_d E ∧ L_d N := by
  let L := l_model_l Kp
  let W := l_model_zf_l Z
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap L M := ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,fun a y =>
    ⟨fun h => ⟨⟨y,l_transitive_l Kp a.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨v,vw⟩ := ZF.exists_omega W
  have same : e.map v=w := (image_omega_kp_l e.map e.inj e.full W K vw).eq_l Z.1 real.1
  obtain ⟨T,fin⟩ := ZF.fseq_space_exists_l I W vw v
  obtain ⟨D,idx⟩ := gs_number_exists_l I W vw fin
  obtainₛ U,u := ⟪v × v⟫ using I
  obtainₛ V,b := ⟪T × U⟫ using I
  obtainₛ idd,idd' := ⟪idₛ(v)⟫ using I
  have le : L.CardinalLessOrEqual I v v := ⟨idd,idd'.1⟩
  obtain ⟨E,ei⟩ := ZF.countable_product_l I W vw ⟨D,idx.function⟩
    (ZF.countable_product_l I W vw le le u) b
  obtain ⟨N,Q,prod,nn⟩ := npair_exists_l I W vw
  have fin' := image_fseq_l W Z e.map e.inj e.full vw (same.symm ▸ real.1) fin
  have up : Npair_d J (e.map v) (e.map N) := ⟨e.map Q,image_product_l e.map e.inj e.full prod,
    KP.kp_bijection_image_l (ZF.modelsKP W) K e.map e.inj e.full nn⟩
  exact ⟨T.val,U.val,V.val,E.val,N.val,⟨same ▸ fin',same ▸ image_product_l e.map e.inj e.full u,
    image_product_l e.map e.inj e.full b,same ▸ image_injection_l e.map e.inj e.full ei⟩,
    same ▸ up,T.property,U.property,V.property,E.property,N.property⟩

/-- The actual response evaluator has the exact bounded digit read. -/
theorem gh_cj_response_relation {w R T U V E o : M.Domain}
    (real : Baire_d J w R) (basis : GhCjNumbering Z w T U V E)
    (oz : ∀ x, ¬ M.mem x o) (ow : M.mem o w) :
    ∃ P, GhResponses (M:=M) w R P ∧ ∀ c x y,
      M.mem c R → M.mem x R → M.mem y R →
      (GhRun P c x y ↔ GhCjEval w T U V E o c x y) := by
  obtainₛ X,prod := ⟪R × R⟫ using J
  obtainₛ W,un := ⟪X ∪ R⟫
  obtainₛ P,_pr,read := ⟪q,y ∈ W | ∃ c ∈ R, ∃ x ∈ R, kpair0_sat_l(q,c,x) ∧ GhCjEval(w,T,U,V,E,o,c,x,y)⟫ using J
  have law c x y (cr : M.mem c R) (xr : M.mem x R) (yr : M.mem y R) :
      GhRun P c x y ↔ GhCjEval w T U V E o c x y := by
    constructor
    · rintro ⟨q,cx,qy⟩
      obtain ⟨_,_,c',_,x',_,p,eval⟩ := (read q y).mp qy
      obtain ⟨rfl,rfl⟩ := J.injective cx p
      exact eval
    · intro eval
      obtain ⟨q,cx⟩ := J.total c x
      exact ⟨q,cx,(read q y).mpr ⟨(un q).mpr (.inl ((prod q).mpr ⟨c,cr,x,xr,cx⟩)),
        (un y).mpr (.inr yr),c,cr,x,xr,cx,eval⟩⟩
  refine ⟨P,?_,law⟩
  intro f mf
  obtain ⟨c,cr,readf⟩ := gh_cj_response_code Z real basis oz ow mf
  exact ⟨c,cr,fun x y xr yr => (law c x y cr xr yr).trans (readf x y xr yr)⟩

include Z in
/-- General finite digit reader on a full transitive inner model.
The same native ω and exact finite-parameter table suffice. -/
theorem gh_cj_digit_image {L : Structure.{0}} (W : L.Models ZF) (e : FullMap L M)
    {w T U V E o c x i a : L.Domain} :
    GhCjDigit w T U V E o c x i a ↔
      GhCjDigit (e.map w) (e.map T) (e.map U) (e.map V) (e.map E) (e.map o)
        (e.map c) (e.map x) (e.map i) (e.map a) := by
  let ρ : Env L 10 := ⟨fun j => [w,T,U,V,E,o,c,x,i,a].get j,fun _ => w⟩
  exact (ghCjDigit_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)).symm.trans
    ((delta0_image_l e.map e.inj e.full (ghCjDigit_delta ..) ρ).trans
      (ghCjDigit_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
        (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)))

include Z in
/-- A real exactly read by the digit table belongs to every transitive
inner model containing the input parameters. The evaluation is not
assumed total internally: native totality is proved digit by digit
from the actual external result, using finite witnesses only. -/
theorem gh_cj_eval_image {L : Structure.{0}} (W : L.Models ZF) (e : FullMap L M)
    {w T U V E o c x : L.Domain} {y : M.Domain}
    (f : Fn0_d (e.map w) (e.map w) y)
    (eval : GhCjEval (e.map w) (e.map T) (e.map U) (e.map V) (e.map E)
      (e.map o) (e.map c) (e.map x) y) :
    ∃ y' : L.Domain, e.map y'=y := by
  let I := kp_pair_l (ZF.modelsKP W)
  obtainₛ (point) y',yf,read := ⟪i ∈ w ↦ a ∈ w | a ∈ w ∧ GhCjDigit(w,T,U,V,E,o,c,x,i,a)⟫ using I
  case total =>
    intro i iw
    obtain ⟨a,aw,ia⟩ := f.2.1 (e.map i) (e.mem.mpr iw)
    obtain ⟨b,bw,rfl⟩ := (e.full w a).mp aw
    have digit := (gh_cj_digit_image Z W e).mpr ((eval _ (e.mem.mpr iw) _ (e.mem.mpr bw)).mp ia)
    exact ⟨b,bw,digit⟩
  case unique =>
    intro i iw b b' h h'
    have hb := (gh_cj_digit_image Z W e).mp h.2
    have hb' := (gh_cj_digit_image Z W e).mp h'.2
    exact e.inj ((fn0_function_l K f).1.2 _ _ _
      ((eval _ (e.mem.mpr iw) _ (e.mem.mpr h.1)).mpr hb)
      ((eval _ (e.mem.mpr iw) _ (e.mem.mpr h'.1)).mpr hb'))
  have up := KP.kp_function_from_to_image_l (ZF.modelsKP W) K e.map e.inj e.full yf
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  refine ⟨y',?_⟩
  apply Fn0_d.ext_l Z.1 (fn0_of_function_l K up) f
  intro i iw
  obtain ⟨i',iw',rfl⟩ := (e.full w i).mp iw
  obtain ⟨b,bw,ib⟩ := yf.2.2 i' iw'
  have dig := (gh_cj_digit_image Z W e).mp ((read i' b).mp ib).2.2
  exact ⟨e.map b,(entry i' b y').mp ib,(eval _ iw _ (e.mem.mpr bw)).mpr dig⟩

#print axioms gh_cj_response_code
#print axioms gh_cj_constructible_numbering
#print axioms gh_cj_response_relation
#print axioms gh_cj_eval_image
end UltimateL.Intro.RankMarker
