import UltimateL_WoodinRemarkGame
import YesMetaZFC.SetTheory.Descriptive.RealPair.Finite
import YesMetaZFC.SetTheory.InnerModel.Relative.Hierarchy
import YesMetaZFC.SetTheory.InnerModel.ProofCode.Syntax
import YesMetaZFC.SetTheory.DependentChoice

/-! Relative Jensen stages admit a single rudimentary presentation.
An actual relative stage below Θ is internally real-surjected in ZF.
The finite rudimentary menu is evaluated using real codes; its iteration
uses the model’s own ω. This does not assert OD reflection across stages. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.models_kpi_l Z
include Z

private theorem jh_step_below_closed {C V A : M.Domain}
    (closed : Rd_closed_d C) (sub : M.MemberSubset A C) (inside : M.mem A C)
    (step : Jh_step_d A V) : M.MemberSubset V C := by
  obtain ⟨D,next,cl⟩ := step
  apply (rd_closure_spec_l K cl).2.2 C closed
  intro t ht
  rcases (next t).mp ht with old | eq
  · exact sub t old
  · exact (Z.1.eq_of_same_members t A eq).symm ▸ inside

/-- Nonzero relative stage as one finite rudimentary closure of the seed
and the actual earlier stages. The entire argument is internal to ZF. -/
theorem ja_flat_rudimentary {S α Y U : M.Domain}
    (level : Ja_d (M := M) S α Y) (nonzero : ∃ β, M.mem β α)
    (flat : ∀ x, M.mem x U ↔ M.mem x S ∨ ∃ β, M.mem β α ∧ Relative.Ja_value_d S β x) :
    Rd_closure_d U Y := by
  have name {β X : M.Domain} (hβ : M.mem β α) (hX : Relative.Ja_value_d S β X) : M.mem X U :=
    (flat X).mpr (.inr ⟨β,hβ,hX⟩)
  have stage {x : M.Domain} (hx : M.mem x Y) :
      ∃ β A D, M.mem β α ∧ Relative.Ja_value_d S β A ∧ Jh_step_d A D ∧ M.mem x D := by
    rcases (ja_equation_l S K level.2 x).mp hx with s | ⟨β,hβ,A,la,D,step,mem⟩
    · obtain ⟨β,hβ⟩ := nonzero
      obtain ⟨A,la⟩ := Relative.ja_value_exists_l S K β
      obtain ⟨D,step⟩ := jh_step_exists_l K A
      exact ⟨β,A,D,hβ,la,step,(jh_step_spec_l K step).2.1 x (ja_seed_l S K la x s)⟩
    · exact ⟨β,A,D,hβ,la,step,mem⟩
  have upper {β γ A B D E : M.Domain} (bα : M.mem β α) (gα : M.mem γ α)
      (a : Relative.Ja_value_d S β A) (b : Relative.Ja_value_d S γ B)
      (d : Jh_step_d A D) (e : Jh_step_d B E) :
      ∃ ξ X C, M.mem ξ α ∧ Relative.Ja_value_d S ξ X ∧ Jh_step_d X C ∧
        M.MemberSubset D C ∧ M.MemberSubset E C := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (level.1.mem bα) (level.1.mem gα) with eq | lt | gt
    · subst γ
      have v := Relative.ja_value_unique_l S K b a
      subst B
      have v := jh_step_unique_l K e d
      subst E
      exact ⟨β,A,D,bα,a,d,fun _ => id,fun _ => id⟩
    · have sub := ja_mono_l S K ((level.1.mem gα).transitive β lt) a b
      exact ⟨γ,B,E,gα,b,e,jh_step_le_l K sub (ja_mem_l S K lt a b) d e,fun _ => id⟩
    · have sub := ja_mono_l S K ((level.1.mem bα).transitive γ gt) b a
      exact ⟨β,A,D,bα,a,d,fun _ => id,jh_step_le_l K sub (ja_mem_l S K gt b a) e d⟩
  have closedY : Rd_closed_d Y := by
    intro k a b c ha hb hc t ht
    obtain ⟨i,A,D,ia,la,sd,ad⟩ := stage ha
    obtain ⟨j,B,E,ja,lb,se,be⟩ := stage hb
    obtain ⟨l,F,G,lla,lf,sg,cg⟩ := stage hc
    obtain ⟨m,H,J,ma,lh,sj,dj,ej⟩ := upper ia ja la lb sd se
    obtain ⟨n,L,T,na,ll,st,jt,gt⟩ := upper ma lla lh lf sj sg
    exact (ja_equation_l S K level.2 t).mpr (.inr ⟨n,na,L,ll,T,st,
      (jh_step_spec_l K st).1 k a b c (jt a (dj a ad)) (jt b (ej b be)) (gt c cg) t ht⟩)
  have subUY : M.MemberSubset U Y := by
    intro x hx
    exact ((flat x).mp hx).elim (ja_seed_l S K level.2 x)
      (fun ⟨β,bα,la⟩ => ja_mem_l S K bα la level.2)
  obtain ⟨C,rc⟩ := rd_closure_exists_l K U
  obtain ⟨closedC,subUC,small⟩ := rd_closure_spec_l K rc
  have subCY := small Y closedY subUY
  let φ : UnarySchema 3 := {
    code := closedₛ .imp (Formula.subset .newest (.bound 1))
      (.forallE (.imp (Relative.ja_value_m (.bound 3) (.bound 1) .newest)
        (Formula.subset .newest (.bound 4)))) }
  let ρ : Env M 3 := ⟨fun i => [α,S,C].get i,fun _ => α⟩
  have sat β : φ.denote ρ β ↔ M.MemberSubset β α →
      ∀ A, Relative.Ja_value_d S β A → M.MemberSubset A C := by
    simp only [schema_eval,φ,Formula.satisfies_imp_iff,Formula.satisfies_forall_iff,
      Formula.satisfies_subset_iff,Relative.ja_value_sat_l]
    rfl
  have down : M.MemberSubset Y C := by
    apply (sat α).mp ((KPi.models_iff_l.mp K).2 φ ρ ?_ α) (fun _ => id) Y level.2
    intro β ih
    apply (sat β).mpr
    intro bα B hB x hx
    rcases (ja_equation_l S K hB x).mp hx with hs | ⟨γ,gβ,A,la,T,st,mem⟩
    · exact subUC x ((flat x).mpr (.inl hs))
    · have ga := bα γ gβ
      have sub := (sat γ).mp (ih γ gβ) (level.1.transitive γ ga) A la
      exact jh_step_below_closed Z closedC sub (subUC A (name ga la)) st x mem
  have eq := Z.1.eq_of_same_members C Y (fun t => ⟨subCY t,down t⟩)
  exact eq ▸ rc


section RealImages
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem baire_union_surj {ω R S H U f g : M.Domain}
    (real : Baire_d I ω R) (un : M.IsUnionOfTwo U S H)
    (fF : M.IsSetFunctionFromTo I f R S) (fO : M.IsSetSurjectiveOnto I f R S)
    (gF : M.IsSetFunctionFromTo I g R H) (gO : M.IsSetSurjectiveOnto I g R H) :
    ∃ a, M.IsSetFunctionFromTo I a R U ∧ M.IsSetSurjectiveOnto I a R U := by
  obtain ⟨J,j⟩ := npair_exists_l I Z real.1
  obtain ⟨b,bR,c,cR,neq⟩ := UltimateL.Intro.Remark44.distinct Z real
  obtainₛ (point) F,hF,read := ⟪x ∈ R ↦ v ∈ U | ∃ p ∈ R, ∃ q ∈ R,
    Rp_d(J,p,q,x) ∧ ((p = b ∧ rd_entry0_sat_l(q,v,f)) ∨
      (p ≠ b ∧ rd_entry0_sat_l(q,v,g)))⟫ using I
  case value =>
    intro x hx
    obtain ⟨p,q,fp,fq,pq⟩ := rp_decode_l I Z j ((real.2 x).mp hx)
    have pr := (real.2 p).mpr fp
    have qr := (real.2 q).mpr fq
    have unique {p' q'} (pR : M.mem p' R) (qR : M.mem q' R) (pq' : Rp_d I J p' q' x) :=
      rp_injective_l I Z.1 j fp fq ((real.2 p').mp pR) ((real.2 q').mp qR) pq pq'
    by_cases h : p = b
    · obtain ⟨v,vs,qv⟩ := fF.2.2 q qr
      refine ⟨v,(un v).mpr (.inl vs),⟨p,pr,q,qr,pq,.inl ⟨h,qv⟩⟩,?_⟩
      rintro y ⟨p',hp',q',hq',pq',law⟩
      obtain ⟨rfl,rfl⟩ := unique hp' hq' pq'
      exact law.elim (fun hy => fF.1.2 _ _ _ qv hy.2) (fun hy => (hy.1 h).elim)
    · obtain ⟨v,vh,qv⟩ := gF.2.2 q qr
      refine ⟨v,(un v).mpr (.inr vh),⟨p,pr,q,qr,pq,.inr ⟨h,qv⟩⟩,?_⟩
      rintro y ⟨p',hp',q',hq',pq',law⟩
      obtain ⟨rfl,rfl⟩ := unique hp' hq' pq'
      exact law.elim (fun hy => (h hy.1).elim) (fun hy => gF.1.2 _ _ _ qv hy.2)
  refine ⟨F,hF,?_⟩
  intro v hv
  rcases (un v).mp hv with vs | vh
  · obtain ⟨q,qr,qv⟩ := fO v vs
    obtain ⟨x,fx,bq⟩ := rp_exists_l I Z j ((real.2 b).mp bR) ((real.2 q).mp qr)
    have xr := (real.2 x).mpr fx
    exact ⟨x,xr,(read x v).mpr ⟨xr,b,bR,q,qr,bq,.inl ⟨rfl,qv⟩⟩⟩
  · obtain ⟨q,qr,qv⟩ := gO v vh
    obtain ⟨x,fx,cq⟩ := rp_exists_l I Z j ((real.2 c).mp cR) ((real.2 q).mp qr)
    have xr := (real.2 x).mpr fx
    exact ⟨x,xr,(read x v).mpr ⟨xr,c,cR,q,qr,cq,.inr ⟨neq.symm,qv⟩⟩⟩

/-- The flat generator set also has an actual real enumeration whenever
the seed does and the nonzero level index is below the model's Θ. The
function choosing all earlier levels is internally formed by replacement. -/
theorem ja_below_theta_generator {ω R S α Y θ f : M.Domain}
    (real : Baire_d I ω R) (ht : Theta I R θ) (aθ : M.mem α θ)
    (pos : ∃ β, M.mem β α) (level : Ja_d (M := M) S α Y)
    (fF : M.IsSetFunctionFromTo I f R S) (fO : M.IsSetSurjectiveOnto I f R S) :
    ∃ U g, Rd_closure_d U Y ∧ M.IsSetFunctionFromTo I g R U ∧
      M.IsSetSurjectiveOnto I g R U := by
  have ontoA : ∃ g, M.IsSetFunctionFromTo I g R α ∧ M.IsSetSurjectiveOnto I g R α :=
    Classical.byContradiction fun no => (ht.2.2 α aθ) ⟨pos,no⟩
  obtain ⟨g,gF,gO⟩ := ontoA
  obtainₛ H,ran,h,hF,edge := ⟪β ∈ α ↦ X | Relative.ja_value_sat_l(S,β,X)⟫ using I
  case total => exact fun β _ => Relative.ja_value_exists_l S K β
  case unique => exact fun _ _ _ _ x y => Relative.ja_value_unique_l S K x y
  have hO : M.IsSetSurjectiveOnto I h α H := fun X hx =>
    ((ran X).mp hx).imp fun β b => ⟨b.1,(edge β X).mpr b⟩
  obtainₛ t,tF,th := ⟪h ∘ g⟫ via gF, hF
  have tO : M.IsSetSurjectiveOnto I t R H := by
    intro X hx
    obtain ⟨a,ha,aX⟩ := hO X hx
    obtain ⟨y,yr,ya⟩ := gO a ha
    exact ⟨y,yr,(th y X).mpr ⟨yr,a,ya,aX⟩⟩
  obtainₛ U,un := ⟪S ∪ H⟫
  have flat X := (un X).trans (or_congr Iff.rfl (ran X))
  obtain ⟨q,qF,qO⟩ := baire_union_surj Z real un fF fO tF tO
  exact ⟨U,q,ja_flat_rudimentary Z level pos flat,qF,qO⟩

section SeedCover

open UltimateL.Intro


private abbrev RealCover (R X : M.Domain) : Prop :=
  ∃ f, M.IsSetFunctionFromTo I f R X ∧ M.IsSetSurjectiveOnto I f R X

private theorem extend_real_covers {ω R : M.Domain} (real : Baire_d I ω R)
    {X Y : M.Domain} (a : RealCover Z R X) (b : RealCover Z R Y) :
    ∃ U, M.IsUnionOfTwo U X Y ∧ RealCover Z R U := by
  obtain ⟨f,fF,fO⟩ := a
  obtain ⟨g,gF,gO⟩ := b
  obtainₛ U, un := ⟪X ∪ Y⟫
  exact ⟨U,un,baire_union_surj Z real un fF fO gF gO⟩

private theorem cover_single {ω R x : M.Domain} (real : Baire_d I ω R) :
    ∃ T, (∀ z, M.mem z T ↔ z = x) ∧ RealCover Z R T := by
  obtainₛ T, hT := ⟪{x}⟫
  obtain ⟨r,hr,_,_,_⟩ := UltimateL.Intro.Remark44.distinct Z real
  obtain ⟨f,fF,rule⟩ := ZF.exists_constantFunction Z I (source := R) ((hT x).mpr rfl)
  exact ⟨T,hT,f,fF,fun y hy => ⟨r,hr,(rule r y).mpr ⟨hr,(hT y).mp hy⟩⟩⟩

private theorem real_graph_pairs_cover {ω R e : M.Domain}
    (real : Baire_d I ω R) (eω : M.mem e ω) :
    ∃ P, RealCover Z R P ∧ (∀ z, M.mem z P ↔ ∃ q, M.mem q R ∧ M.mem z q) := by
  obtain ⟨J,j⟩ := npair_exists_l I Z real.1
  obtainₛ P, ran, f, fF, read := ⟪x ∈ R ↦ v |
    ∃ r ∈ R, ∃ s ∈ R, Rp_d(J,r,s,x) ∧
    ∃ i ∈ ω, ∃ a ∈ ω, rd_entry0_sat_l(e,i,s) ∧ rd_entry0_sat_l(i,a,r) ∧
      kpair0_sat_l(v,i,a)⟫ using I
  case total =>
    intro x hx
    obtain ⟨r,s,rf,sf,pr⟩ := rp_decode_l I Z j ((real.2 x).mp hx)
    obtain ⟨i,hi,hsi⟩ := sf.2.2 e eω
    obtain ⟨a,ha,hra⟩ := rf.2.2 i hi
    obtain ⟨v,hv⟩ := I.total i a
    exact ⟨v,r,(real.2 r).mpr rf,s,(real.2 s).mpr sf,pr,i,hi,a,ha,hsi,hra,hv⟩
  case unique =>
    rintro x _ v w ⟨r,hr,s,hs,p1,i,_,a,_,hsi,hra,hv⟩
      ⟨r',hr',s',hs',p2,i',_,a',_,hsi',hra',hw⟩
    have rf := (real.2 r).mp hr
    have sf := (real.2 s).mp hs
    obtain ⟨rfl,rfl⟩ := rp_injective_l I Z.1 j rf sf ((real.2 r').mp hr') ((real.2 s').mp hs') p1 p2
    have eqi := sf.1.2 e i i' hsi hsi'
    subst i'
    have eqa := rf.1.2 i a a' hra hra'
    subst a'
    exact I.unique hv hw
  refine ⟨P, ⟨f,fF,fun z hz => ((ran z).mp hz).imp fun x hx => ⟨hx.1,(read x z).mpr hx⟩⟩, ?_⟩
  intro v
  rw [ran v]
  constructor
  · rintro ⟨x,_,r,hr,_,_,_,i,_,a,_,_,hra,hv⟩
    obtain ⟨p,hp,pr⟩ := hra
    exact ⟨r,hr,I.unique hp hv ▸ pr⟩
  · rintro ⟨r,hr,hv⟩
    have rf := (real.2 r).mp hr
    obtain ⟨i,a,hva⟩ := rf.1.1 v hv
    have edge : M.PairMember I i a r := ⟨v,hva,hv⟩
    have iω := rf.input_mem_of_pairMember edge
    have aω := rf.output_mem_of_pairMember edge
    obtain ⟨s,sf,sread⟩ := ZF.exists_constantFunction Z I (source := ω) iω
    have sr := (real.2 s).mpr sf
    obtain ⟨x,xf,hx⟩ := rp_exists_l I Z j rf sf
    exact ⟨x,(real.2 x).mpr xf,r,hr,s,sr,hx,i,iω,a,aω,(sread e i).mpr ⟨eω,rfl⟩,edge,hva⟩


private theorem real_components_cover {ω R P e d : M.Domain}
    (real : Baire_d I ω R) (ne : d ≠ e)
    (pCv : RealCover Z R P)
    (pairs : ∀ p, M.mem p P → ∃ i a, KPair_d M p i a) :
    ∃ C, RealCover Z R C ∧ (∀ q, M.mem q C ↔ ∃ p, M.mem p P ∧ M.mem q p) := by
  obtain ⟨f,fF,fO⟩ := pCv
  have build (mode : M.Domain) : ∃ T, RealCover Z R T ∧ ∀ q, M.mem q T ↔
      ∃ p i a, M.mem p P ∧ KPair_d M p i a ∧
        ((mode = e ∧ Pair_d M q i i) ∨ (mode ≠ e ∧ Pair_d M q i a)) := by
    obtainₛ T, ran, g,gF,read := ⟪x ∈ R ↦ q |
      ∃ p ∈ P, ∃ i a, rd_entry0_sat_l(x,p,f) ∧ kpair0_sat_l(p,i,a) ∧
        ((mode = e ∧ pair0_sat_l(q,i,i)) ∨ (mode ≠ e ∧ pair0_sat_l(q,i,a)))⟫ using I
    case total =>
      intro x hx
      obtain ⟨p,hp,hxp⟩ := fF.2.2 x hx
      obtain ⟨i,a,hpair⟩ := pairs p hp
      by_cases b : mode = e
      · obtain ⟨q,hq⟩ := KP.exists_pair (ZF.modelsKP Z) i i
        exact ⟨q,p,hp,i,a,hxp,hpair,.inl ⟨b,hq⟩⟩
      · obtain ⟨q,hq⟩ := KP.exists_pair (ZF.modelsKP Z) i a
        exact ⟨q,p,hp,i,a,hxp,hpair,.inr ⟨b,hq⟩⟩
    case unique =>
      rintro x _ q w ⟨p,_,i,a,xp,hp,qh⟩ ⟨p',_,i',a',xp',hp',wh⟩
      have h := fF.1.2 x p p' xp xp'
      subst p'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp hp'
      rcases qh with h | h <;> rcases wh with k | k
      · exact Z.1.eq_of_same_members q w fun y => (h.2 y).trans (k.2 y).symm
      · exact False.elim (k.1 h.1)
      · exact False.elim (h.1 k.1)
      · exact Z.1.eq_of_same_members q w fun y => (h.2 y).trans (k.2 y).symm
    refine ⟨T,⟨g,gF,fun q hq => ((ran q).mp hq).imp fun x hx => ⟨hx.1,(read x q).mpr hx⟩⟩,?_⟩
    intro q
    rw [ran q]
    constructor
    · rintro ⟨x,_,p,hp,i,a,_,hpair,h⟩
      exact ⟨p,i,a,hp,hpair,h⟩
    · rintro ⟨p,i,a,hp,hpair,h⟩
      obtain ⟨x,hx,hxp⟩ := fO p hp
      exact ⟨x,hx,p,hp,i,a,hxp,hpair,h⟩
  obtain ⟨A,aCv,a⟩ := build e
  obtain ⟨B,bCv,b⟩ := build d
  obtain ⟨C,un,cCv⟩ := extend_real_covers Z real aCv bCv
  refine ⟨C,cCv,fun q => (un q).trans ?_⟩
  constructor
  · rintro (qa | qb)
    · obtain ⟨p,i,u,hp,k,h | h⟩ := (a q).mp qa
      · obtain ⟨s,_,hs,_,hp'⟩ := k
        have eq := Z.1.eq_of_same_members q s fun v =>
          (h.2 v).trans ((hs v).trans ⟨Or.inl, fun r => r.elim id id⟩).symm
        exact ⟨p,hp,eq ▸ (hp' s).mpr (.inl rfl)⟩
      · exact False.elim (h.1 rfl)
    · obtain ⟨p,i,u,hp,k,h | h⟩ := (b q).mp qb
      · exact False.elim (ne h.1)
      · obtain ⟨_,s,_,hs,hp'⟩ := k
        have eq := Z.1.eq_of_same_members q s fun v => (h.2 v).trans (hs v).symm
        exact ⟨p,hp,eq ▸ (hp' s).mpr (.inr rfl)⟩
  · rintro ⟨p,hp,hqp⟩
    obtain ⟨i,u,k⟩ := pairs p hp
    obtain ⟨s,t,hs,hh,st⟩ := k
    rcases (st q).mp hqp with rfl | rfl
    · exact .inl ((a q).mpr ⟨p,i,u,hp,⟨q,t,hs,hh,st⟩,.inl ⟨rfl,fun v =>
        (hs v).trans ⟨Or.inl,fun r => r.elim id id⟩⟩⟩)
    · exact .inr ((b q).mpr ⟨p,i,u,hp,⟨s,q,hs,hh,st⟩,.inr ⟨ne,hh⟩⟩)

private theorem real_omega_cover {ω R e : M.Domain}
    (real : Baire_d I ω R) (eω : M.mem e ω) : RealCover Z R ω := by
  obtainₛ (point) f, fF, hf := ⟪x ∈ R ↦ i ∈ ω | rd_entry0_sat_l(e,i,x)⟫ using I
  case value =>
    intro x hx
    have fx := (real.2 x).mp hx
    obtain ⟨i,hi,hxi⟩ := fx.2.2 e eω
    exact ⟨i,hi,hxi,fun j hj => fx.1.2 e i j hxi hj⟩
  refine ⟨f,fF,fun i hi => ?_⟩
  obtain ⟨x,fx,hx⟩ := ZF.exists_constantFunction Z I (source := ω) hi
  have xr := (real.2 x).mpr fx
  exact ⟨x,xr,(hf x i).mpr ⟨xr,(hx e i).mpr ⟨eω,rfl⟩⟩⟩

/-- The actual transitive seed used in \(L(A,\mathbb R)\) is internally
real-surjected in ZF, not just externally countable. -/
theorem seed_surjected_by_reals {ω R A S : M.Domain}
    (real : Baire_d I ω R) (ar : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) :
    ∃ f, M.IsSetFunctionFromTo I f R S ∧ M.IsSetSurjectiveOnto I f R S := by
  obtain ⟨p,pair,tc⟩ := seed
  obtain ⟨e,he,eω⟩ := real.1.1.1
  obtain ⟨d,sd,dω⟩ := real.1.1.2 e eω
  have ne : d ≠ e := fun eq => he e (eq ▸ sd.predecessor_mem)
  obtain ⟨P,pCv,pHit⟩ := real_graph_pairs_cover Z real eω
  have pair_fields p' (hp : M.mem p' P) :
      ∃ i a, M.mem i ω ∧ M.mem a ω ∧ KPair_d M p' i a := by
    obtain ⟨r,hr,hp'⟩ := (pHit p').mp hp
    have rf := (real.2 r).mp hr
    obtain ⟨i,a,hk⟩ := rf.1.1 p' hp'
    have edge : M.PairMember I i a r := ⟨p',hk,hp'⟩
    exact ⟨i,a,rf.input_mem_of_pairMember edge,rf.output_mem_of_pairMember edge,hk⟩
  obtain ⟨C,cCv,cHit⟩ := real_components_cover Z real ne pCv
    (fun p' hp => (pair_fields p' hp).elim fun i h => h.elim fun a h => ⟨i,a,h.2.2⟩)
  obtain ⟨id,idF,idO⟩ := ZF.exists_identityBijection Z I R
  obtain ⟨X,xun,xCv⟩ := extend_real_covers Z real (show RealCover Z R R from ⟨id,idF.1,idO⟩) pCv
  obtain ⟨Y,yun,yCv⟩ := extend_real_covers Z real cCv (real_omega_cover Z real eω)
  obtain ⟨V,vun,vCv⟩ := extend_real_covers Z real xCv yCv
  obtain ⟨A₁,ha,aCv⟩ := cover_single Z (x := A) real
  obtain ⟨R₁,hr,rCv⟩ := cover_single Z (x := R) real
  obtain ⟨P₁,hp,pCv'⟩ := cover_single Z (x := p) real
  obtain ⟨X',ux,x'Cv⟩ := extend_real_covers Z real aCv rCv
  obtain ⟨Y',uy,y'Cv⟩ := extend_real_covers Z real x'Cv pCv'
  obtain ⟨T,ut,tCv⟩ := extend_real_covers Z real vCv y'Cv
  have hits x : M.mem x T ↔
      ((M.mem x R ∨ M.mem x P) ∨ (M.mem x C ∨ M.mem x ω)) ∨ ((x = A ∨ x = R) ∨ x = p) := by
    rw [ut, vun, xun, yun, uy, ux, ha, hr, hp]
  have trans : M.TransitiveSet T := by
    intro x hx z hz
    apply (hits z).mpr
    rcases (hits x).mp hx with ((h | h) | (h | h)) | ((rfl | rfl) | rfl)
    · exact .inl (.inl (.inr ((pHit z).mpr ⟨x,h,hz⟩)))
    · exact .inl (.inr (.inl ((cHit z).mpr ⟨x,h,hz⟩)))
    · obtain ⟨q,hq,hxq⟩ := (cHit x).mp h
      obtain ⟨i,a,hi,ha,k⟩ := pair_fields q hq
      have zz := (kpair_union_l M k z).mp ⟨x,hxq,hz⟩
      exact .inl (.inr (.inr (zz.elim (fun eq => eq.symm ▸ hi) (fun eq => eq.symm ▸ ha))))
    · exact .inl (.inr (.inr (real.1.transitive (ZF.modelsKP Z) x h z hz)))
    · exact .inl (.inl (.inl (ar z hz)))
    · exact .inl (.inl (.inl hz))
    · exact .inr (.inl ((pair z).mp hz))
  have intoT := tc.2.2 T trans ((hits p).mpr (.inr (.inr rfl)))
  have aS : M.mem A S := tc.1 p tc.2.1 A ((pair A).mpr (.inl rfl))
  have rS : M.mem R S := tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have pSub q (hq : M.mem q P) : M.mem q S := by
    obtain ⟨r,hr,hqr⟩ := (pHit q).mp hq
    exact tc.1 r (tc.1 R rS r hr) q hqr
  have intoS : M.MemberSubset T S := by
    intro x hx
    rcases (hits x).mp hx with ((h | h) | (h | h)) | ((rfl | rfl) | rfl)
    · exact tc.1 R rS x h
    · exact pSub x h
    · obtain ⟨q,hq,hxq⟩ := (cHit x).mp h
      exact tc.1 q (pSub q hq) x hxq
    · obtain ⟨r,hr,_,_,_⟩ := UltimateL.Intro.Remark44.distinct Z real
      obtain ⟨a,_,q,hq,hqr⟩ := ((real.2 r).mp hr).2.2 x h
      obtain ⟨s,hs,hxs⟩ := (kpair_union_l M hq x).mpr (.inl rfl)
      exact tc.1 s (tc.1 q (tc.1 r (tc.1 R rS r hr) q hqr) s hs) x hxs
    · exact aS
    · exact rS
    · exact tc.2.1
  have eq := Z.1.eq_of_same_members T S (fun x => ⟨intoS x,intoT x⟩)
  exact eq ▸ tCv

end SeedCover

section RudimentaryCover

open YesMetaZFC.SetTheory.Internal

private set_predicate RudSelect_d / rud_select_m (n a b c y) in M satisfies rud_select_sat_l :=
  ⟪(⋁ˡ k ∈ rd_menu_l, num0_sat_l[pc_tag_l k] (n) ∧ rd_graph_sat_l[k] (a,b,c,y)) ∨
      ((¬ (⋁ˡ k ∈ rd_menu_l, num0_sat_l[pc_tag_l k] (n))) ∧ y = a)⟫

private theorem select_read {n a b c y : M.Domain} :
    RudSelect_d n a b c y ↔
      (∃ k, Num_d (pc_tag_l k) n ∧ Rd_fun_d k a b c y) ∨
        ((¬ ∃ k, Num_d (pc_tag_l k) n) ∧ y = a) := by
  unfold RudSelect_d
  exact or_congr
    ⟨fun ⟨k,_,h⟩ => ⟨k,h⟩, fun ⟨k,h⟩ => ⟨k,rd_menu_mem_l k,h⟩⟩
    (and_congr (not_congr ⟨fun ⟨k,_,h⟩ => ⟨k,h⟩,
      fun ⟨k,h⟩ => ⟨k,rd_menu_mem_l k,h⟩⟩) ⟨Z.1.eq_of_same_members y a,fun h => h ▸ fun _ => Iff.rfl⟩)

private theorem select_unique {n a b c y w : M.Domain}
    (h : RudSelect_d n a b c y) (g : RudSelect_d n a b c w) : y = w := by
  rcases (select_read Z).mp h with ⟨k,tag,h⟩ | ⟨none,rfl⟩ <;>
    rcases (select_read Z).mp g with ⟨j,tag',g⟩ | ⟨none',h'⟩
  · have eq := pc_tag_inj_l (num_injective_l (ZF.modelsKP Z) tag tag')
    subst j
    exact rd_fun_unique_l Z.1 h g
  · exact False.elim (none' ⟨k,tag⟩)
  · exact False.elim (none ⟨j,tag'⟩)
  · exact h'.symm

variable {𝒞 : OrderedPairConvention} (I' : 𝒞.Interpretation M) in
private set_predicate RudGrow_d / rud_grow_m (R ω J e C f t Y) in M using I' satisfies rud_grow_sat_l :=
  ⟪∃ n ∈ ω, ∃ p ∈ R, ∃ q ∈ R, ∃ s ∈ R, ∃ x ∈ R, ∃ y ∈ R, ∃ z ∈ R,
    Rp_d(J,p,q,t) ∧ Rp_d(J,x,s,q) ∧ Rp_d(J,y,z,s) ∧ rd_entry0_sat_l(e,n,p) ∧
    ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, rd_entry0_sat_l(x,a,f) ∧ rd_entry0_sat_l(y,b,f) ∧
      rd_entry0_sat_l(z,c,f) ∧ rud_select_sat_l(n,a,b,c,Y)⟫

private theorem decode_pair_real {ω R J t : M.Domain}
    (real : Baire_d I ω R) (pair : Npair_d I ω J) (ht : M.mem t R) :
    ∃ x y, M.mem x R ∧ M.mem y R ∧ Rp_d I J x y t := by
  obtain ⟨x,y,hx,hy,law⟩ := rp_decode_l I Z pair ((real.2 t).mp ht)
  exact ⟨x,y,(real.2 x).mpr hx,(real.2 y).mpr hy,law⟩

private theorem encode_pair_real {ω R J x y : M.Domain}
    (real : Baire_d I ω R) (pair : Npair_d I ω J) (hx : M.mem x R) (hy : M.mem y R) :
    ∃ t, M.mem t R ∧ Rp_d I J x y t := by
  obtain ⟨t,ht,law⟩ := rp_exists_l I Z pair ((real.2 x).mp hx) ((real.2 y).mp hy)
  exact ⟨t,(real.2 t).mpr ht,law⟩

private theorem real_pair_unique {ω R J x y u v t : M.Domain}
    (real : Baire_d I ω R) (pair : Npair_d I ω J)
    (hx : M.mem x R) (hy : M.mem y R) (hu : M.mem u R) (hv : M.mem v R)
    (ht : Rp_d I J x y t) (ht' : Rp_d I J u v t) : x = u ∧ y = v :=
  rp_injective_l I Z.1 pair ((real.2 x).mp hx) ((real.2 y).mp hy)
    ((real.2 u).mp hu) ((real.2 v).mp hv) ht ht'

private theorem grow_function {ω R J e C f : M.Domain}
    (real : Baire_d I ω R) (pair : Npair_d I ω J) (eω : M.mem e ω) (closed : Rd_closed_d C)
    (fF : M.IsSetFunctionFromTo I f R C) :
    ∃ g, M.IsSetFunctionFromTo I g R C ∧ ∀ t Y,
      M.PairMember I t Y g ↔ M.mem t R ∧ RudGrow_d I R ω J e C f t Y := by
  obtainₛ (point) g,gF,read := ⟪t ∈ R ↦ Y ∈ C |
    rud_grow_sat_l(R,ω,J,e,C,f,t,Y)⟫ using I
  case value =>
    intro t ht
    obtain ⟨p,q,hp,hq,pq⟩ := decode_pair_real Z real pair ht
    obtain ⟨x,s,hx,hs,xs⟩ := decode_pair_real Z real pair hq
    obtain ⟨y,z,hy,hz,yz⟩ := decode_pair_real Z real pair hs
    have pF := (real.2 p).mp hp
    obtain ⟨n,hn,en⟩ := pF.2.2 e eω
    obtain ⟨a,ha,xa⟩ := fF.2.2 x hx
    obtain ⟨b,hb,yb⟩ := fF.2.2 y hy
    obtain ⟨c,hc,zc⟩ := fF.2.2 z hz
    have out : ∃ Y, M.mem Y C ∧ RudSelect_d n a b c Y := by
      by_cases h : ∃ k, Num_d (pc_tag_l k) n
      · obtain ⟨k,tag⟩ := h
        obtain ⟨u,hu⟩ := rd_fun_exists_l (ZF.modelsKP Z) k a b c
        exact ⟨u,closed k a b c ha hb hc u hu,(select_read Z).mpr (.inl ⟨k,tag,hu⟩)⟩
      · exact ⟨a,ha,(select_read Z).mpr (.inr ⟨h,rfl⟩)⟩
    obtain ⟨Y,YC,Yrule⟩ := out
    refine ⟨Y,YC,⟨n,hn,p,hp,q,hq,s,hs,x,hx,y,hy,z,hz,pq,xs,yz,en,a,ha,b,hb,c,hc,xa,yb,zc,Yrule⟩,?_⟩
    rintro W ⟨n',_,p',hp',q',hq',s',hs',x',hx',y',hy',z',hz',pq',xs',yz',en',a',_,b',_,c',_,
      xa',yb',zc',Wrule⟩
    obtain ⟨rfl,rfl⟩ := real_pair_unique Z real pair hp hq hp' hq' pq pq'
    obtain ⟨rfl,rfl⟩ := real_pair_unique Z real pair hx hs hx' hs' xs xs'
    obtain ⟨rfl,rfl⟩ := real_pair_unique Z real pair hy hz hy' hz' yz yz'
    have nEq := pF.1.2 e n n' en en'
    have aEq := fF.1.2 x a a' xa xa'
    have bEq := fF.1.2 y b b' yb yb'
    have cEq := fF.1.2 z c c' zc zc'
    subst n'; subst a'; subst b'; subst c'
    exact select_unique Z Yrule Wrule
  exact ⟨g,gF,read⟩


private theorem grow_value {ω R J e C f g n x y z a b c Y : M.Domain}
    (real : Baire_d I ω R) (pair : Npair_d I ω J) (eω : M.mem e ω)
    (read : ∀ t Y, M.PairMember I t Y g ↔ M.mem t R ∧ RudGrow_d I R ω J e C f t Y)
    (nω : M.mem n ω) (hx : M.mem x R) (hy : M.mem y R) (hz : M.mem z R)
    (ha : M.mem a C) (hb : M.mem b C) (hc : M.mem c C)
    (ea : M.PairMember I x a f) (eb : M.PairMember I y b f) (ec : M.PairMember I z c f)
    (law : RudSelect_d n a b c Y) :
    ∃ t, M.mem t R ∧ M.PairMember I t Y g := by
  obtain ⟨p,pF,pr⟩ := ZF.exists_constantFunction Z I (source := ω) nω
  have hp := (real.2 p).mpr pF
  obtain ⟨s,hs,yz⟩ := encode_pair_real Z real pair hy hz
  obtain ⟨q,hq,xs⟩ := encode_pair_real Z real pair hx hs
  obtain ⟨t,ht,pq⟩ := encode_pair_real Z real pair hp hq
  exact ⟨t,ht,(read t Y).mpr ⟨ht,n,nω,p,hp,q,hq,s,hs,x,hx,y,hy,z,hz,pq,xs,yz,
    (pr e n).mpr ⟨eω,rfl⟩,a,ha,b,hb,c,hc,ea,eb,ec,law⟩⟩

private set_predicate StageHit_d / stage_hit_m (R H F i u) in M satisfies stage_hit_sat_l :=
  ⟪∃ f ∈ H, ∃ r ∈ R, rd_entry0_sat_l(i,f,F) ∧ rd_entry0_sat_l(r,u,f)⟫

/-- Rudimentary closure preserves being internally surjected by Baire
space, in ZF. The finitely many operation labels are standard; the
constructed sequence of function graphs runs over the model's own ω. -/
theorem rudimentary_closure_surjected_by_reals {ω R U C f : M.Domain}
    (real : Baire_d I ω R) (closure : Rd_closure_d U C)
    (fF : M.IsSetFunctionFromTo I f R U) (fO : M.IsSetSurjectiveOnto I f R U) :
    ∃ a, M.IsSetFunctionFromTo I a R C ∧ M.IsSetSurjectiveOnto I a R C := by
  obtain ⟨closed,uc,least⟩ := rd_closure_spec_l K closure
  obtain ⟨J,pair⟩ := npair_exists_l I Z real.1
  obtain ⟨e,he,eω⟩ := real.1.1.1
  obtain ⟨H,hH⟩ := ZF.exists_functionSpace Z I R C
  have fH : M.mem f H := (hH f).mpr
    ⟨fF.1, fF.2.1, fun r hr => (fF.2.2 r hr).imp fun u h => ⟨uc u h.1,h.2⟩⟩
  obtainₛ (point) step, stepF, stepRead := ⟪f₁ ∈ H ↦ g ∈ H |
    Formula.satisfies_isRelation_iff(g) ∧
      (∀ t Y, rd_entry0_sat_l(t,Y,g) ↔ t ∈ R ∧ rud_grow_sat_l(R,ω,J,e,C,f₁,t,Y))⟫ using I
  case value =>
    intro f₁ hf₁
    obtain ⟨g,gF,gread⟩ := grow_function Z real pair eω closed ((hH f₁).mp hf₁)
    exact ⟨g,(hH g).mpr gF,⟨gF.1.1,gread⟩,fun g' hw =>
      gF.1.1.eq_of_pairMember_iff Z.1 hw.1 (fun t Y => (gread t Y).trans (hw.2 t Y).symm)⟩
  obtain ⟨F,FF,Fzero,Fsucc⟩ := ZFC.iterate_l I Z real.1 stepF fH
  have edge (i j g h : M.Domain) (suc : M.SuccessorOf j i)
      (iG : M.PairMember I i g F) (jH : M.PairMember I j h F) :=
    ((stepRead g h).mp (Fsucc i j g h suc iG jH)).2.2
  have hn0 : ¬ ∃ k, Num_d (pc_tag_l k) e := by
    rintro ⟨k,kn⟩
    exact Nat.ne_of_gt (pc_tag_pos_l k) (num_injective_l (ZF.modelsKP Z) kn he)
  have adj {i j : M.Domain} (jI : M.mem j ω) (suc : M.SuccessorOf j i)
      {u : M.Domain} (hit : StageHit_d R H F i u) : StageHit_d R H F j u := by
    obtain ⟨g,gH,r,rR,iG,rg⟩ := hit
    obtain ⟨h,hH',jH'⟩ := FF.2.2 j jI
    have uC := ((hH g).mp gH).output_mem_of_pairMember rg
    obtain ⟨t,tR,tu⟩ := grow_value Z real pair eω (edge i j g h suc iG jH') eω rR rR rR
      uC uC uC rg rg rg ((select_read Z).mpr (.inr ⟨hn0,rfl⟩))
    exact ⟨h,hH',t,tR,jH',tu⟩
  have pers : ∀ j, M.mem j ω → ∀ i, M.mem i j →
      ∀ x, M.mem x C → StageHit_d R H F i x → StageHit_d R H F j x := by
    apply real.1.induction (fun j => ∀ i, M.mem i j →
      ∀ x, M.mem x C → StageHit_d R H F i x → StageHit_d R H F j x)
    · obtainₛ D,hD := ⟪j ∈ ω | ∀ i ∈ j, ∀ x ∈ C,
        stage_hit_sat_l(R,H,F,i,x) → stage_hit_sat_l(R,H,F,j,x)⟫ using I
      exact ⟨D,hD⟩
    · intro e' he' i hi
      exact (he' i hi).elim
    · intro j jω ih k suc i hi x xC hit
      obtain ⟨k',sk',k'ω⟩ := real.1.1.2 j jω
      have kω : M.mem k ω := (Z.1.eq_of_same_members k' k (fun v => (sk' v).trans (suc v).symm)) ▸ k'ω
      rcases (suc i).mp hi with hi | same
      · exact adj kω suc (ih i hi x xC hit)
      · exact adj kω suc ((Z.1.eq_of_same_members i j same) ▸ hit)
  obtainₛ T,tHit := ⟪x ∈ C | ∃ i ∈ ω, stage_hit_sat_l(R,H,F,i,x)⟫ using I
  have hitC {i x : M.Domain} (h : StageHit_d R H F i x) : M.mem x C := by
    obtain ⟨g,gH,r,_,_,rg⟩ := h
    exact ((hH g).mp gH).output_mem_of_pairMember rg
  have two {i j a b : M.Domain} (hi : M.mem i ω) (hj : M.mem j ω)
      (ah : StageHit_d R H F i a) (bh : StageHit_d R H F j b) :
      ∃ k, M.mem k ω ∧ StageHit_d R H F k a ∧ StageHit_d R H F k b ∧
        (i = k ∨ M.mem i k) := by
    have ord := real.1.isOrdinal (ZF.modelsKP Z)
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z)
      (ord.mem hi) (ord.mem hj) with rfl | lt | gt
    · exact ⟨i,hi,ah,bh,.inl rfl⟩
    · exact ⟨j,hj,pers j hj i lt a (hitC ah) ah,bh,.inr lt⟩
    · exact ⟨i,hi,ah,pers i hi j gt b (hitC bh) bh,.inl rfl⟩
  have tClosed : Rd_closed_d T := by
    intro k a b c aT bT cT u ku
    obtain ⟨aC,i,iω,ai⟩ := (tHit a).mp aT
    obtain ⟨bC,j,jω,bj⟩ := (tHit b).mp bT
    obtain ⟨cC,l,lω,cl⟩ := (tHit c).mp cT
    obtain ⟨m,mω,am,bm,_⟩ := two iω jω ai bj
    obtain ⟨n,nω,an,cn,mn⟩ := two mω lω am cl
    have bn : StageHit_d R H F n b := mn.elim (fun eq => eq ▸ bm)
      (fun lt => pers n nω m lt b bC bm)
    obtain ⟨g,gH,x,xr,ng,xa⟩ := an
    obtain ⟨g',g'H,y,yr,ng',yb⟩ := bn
    obtain ⟨g'',g''H,z,zr,ng'',zc⟩ := cn
    have ge := FF.1.2 n g g' ng ng'
    have ge' := FF.1.2 n g g'' ng ng''
    subst g'; subst g''
    obtain ⟨d,sd,dω⟩ := real.1.1.2 n nω
    obtain ⟨h,hH',dh⟩ := FF.2.2 d dω
    obtain ⟨p,pk⟩ := num_exists_l (ZF.modelsKP Z) (pc_tag_l k)
    have pω := num_mem_l Z.1 real.1 pk
    obtain ⟨t,tr,tu⟩ := grow_value Z real pair eω (edge n d g h sd ng dh) pω xr yr zr
      aC bC cC xa yb zc ((select_read Z).mpr (.inl ⟨k,pk,ku⟩))
    exact (tHit u).mpr ⟨closed k a b c aC bC cC u ku,d,dω,h,hH',t,tr,dh,tu⟩
  have uT : M.MemberSubset U T := by
    intro u hu
    obtain ⟨x,xR,xu⟩ := fO u hu
    exact (tHit u).mpr ⟨uc u hu,e,eω,f,fH,x,xR,Fzero e he,xu⟩
  have eq := Z.1.eq_of_same_members T C fun x =>
    ⟨fun hx => ((tHit x).mp hx).1,least T tClosed uT x⟩
  subst T
  obtainₛ (point) g,gF,gread := ⟪t ∈ R ↦ x ∈ C | ∃ p ∈ R, ∃ q ∈ R, ∃ i ∈ ω, ∃ h ∈ H,
    Rp_d(J,p,q,t) ∧ rd_entry0_sat_l(e,i,p) ∧ rd_entry0_sat_l(i,h,F) ∧ rd_entry0_sat_l(q,x,h)⟫ using I
  case value =>
    intro t ht
    obtain ⟨p,q,pr,qr,pq⟩ := decode_pair_real Z real pair ht
    have pf := (real.2 p).mp pr
    obtain ⟨i,iω,pi⟩ := pf.2.2 e eω
    obtain ⟨h,hH',ih⟩ := FF.2.2 i iω
    have hf := (hH h).mp hH'
    obtain ⟨x,xC,qx⟩ := hf.2.2 q qr
    refine ⟨x,xC,⟨p,pr,q,qr,i,iω,h,hH',pq,pi,ih,qx⟩,?_⟩
    rintro x' ⟨p',pr',q',qr',i',_,h',_,pq',pi',ih',qx'⟩
    obtain ⟨rfl,rfl⟩ := real_pair_unique Z real pair pr qr pr' qr' pq pq'
    have ie := pf.1.2 e i i' pi pi'
    subst i'
    have heq := FF.1.2 i h h' ih ih'
    subst h'
    exact hf.1.2 q x x' qx qx'
  refine ⟨g,gF,fun x xC => ?_⟩
  obtain ⟨_,i,iω,h,hH',q,qr,ih,qx⟩ := (tHit x).mp xC
  obtain ⟨p,pf,pr⟩ := ZF.exists_constantFunction Z I (source := ω) iω
  have pR := (real.2 p).mpr pf
  obtain ⟨t,tr,pq⟩ := encode_pair_real Z real pair pR qr
  exact ⟨t,tr,(gread t x).mpr ⟨tr,p,pR,q,qr,i,iω,h,hH',pq,(pr e i).mpr ⟨eω,rfl⟩,ih,qx⟩⟩

end RudimentaryCover

/-- The actual relative Jensen level below the internal Θ of Baire
space is itself the range of one internal function on the reals. The
seed, level recursion, and rudimentary closure are the library's actual
relations. No condensation, OD reflection, or AD axiom is assumed. -/
theorem ja_below_theta_surjected_by_reals {ω R A S α Y θ : M.Domain}
    (real : Baire_d I ω R) (theta : Theta I R θ) (below : M.mem α θ)
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (level : Ja_d (M := M) S α Y) :
    ∃ f, M.IsSetFunctionFromTo I f R Y ∧ M.IsSetSurjectiveOnto I f R Y := by
  obtain ⟨f,fF,fO⟩ := seed_surjected_by_reals Z real sub seed
  by_cases pos : ∃ β, M.mem β α
  · obtain ⟨U,g,h,gF,gO⟩ := ja_below_theta_generator Z real theta below pos level fF fO
    exact rudimentary_closure_surjected_by_reals Z real h gF gO
  · have eq : Y = S := Relative.ja_zero_l S K (fun β h => pos ⟨β,h⟩) level.2
    exact eq.symm ▸ ⟨f,fF,fO⟩

/-- A real-sized family of sets of reals need not itself be a set of reals.
Its Jensen seed still has an actual real enumeration. In particular this
applies to an entire signed principal pointclass, not just its generator. -/
theorem family_seed_surjected_by_reals {w R P S G : M.Domain}
    (real : Baire_d I w R) (pr : ∀ Y, M.mem Y P → M.MemberSubset Y R)
    (pn : ∃ y, M.mem y P) (fn : M.IsSetFunction I G)
    (cover : ∀ Y, M.mem Y P → ∃ r, M.mem r R ∧ Rd_entry_d r Y G)
    (sd : Seed (M:=M) P R S) :
    ∃ F, M.IsSetFunctionFromTo I F R S ∧ M.IsSetSurjectiveOnto I F R S := by
  obtain ⟨b,bp⟩ := pn
  obtainₛ (point) g,fg,gr := ⟪x ∈ R ↦ y ∈ P |
    (y ∈ P ∧ rd_entry0_sat_l(x,y,G)) ∨ (y=b ∧ ¬(∃ u ∈ P, rd_entry0_sat_l(x,u,G)))⟫ using I
  case value =>
    intro x _
    by_cases inP : ∃ y, M.mem y P ∧ Rd_entry_d x y G
    · obtain ⟨y,yp,xy⟩ := inP
      exact ⟨y,yp,.inl ⟨yp,xy⟩,fun z h => h.elim (fun xz => fn.2 _ _ _ xy xz.2)
        (fun t => (t.2 ⟨y,yp,xy⟩).elim)⟩
    · exact ⟨b,bp,.inr ⟨rfl,inP⟩,fun z h => h.elim
        (fun xz => (inP ⟨z,xz⟩).elim)
        (fun eq => eq.1.symm)⟩
  have pcov : RealCover Z R P := ⟨g,fg,fun Y yp => by
    obtain ⟨r,rr,ry⟩ := cover Y yp
    exact ⟨r,rr,(gr r Y).mpr ⟨rr,Or.inl ⟨yp,ry⟩⟩⟩⟩
  obtain ⟨Q,base⟩ := seed_exists Z R R
  have rcov := seed_surjected_by_reals Z real (fun _ => id) base
  obtain ⟨p,pair,tc⟩ := sd
  obtain ⟨PS,ps,pcs⟩ := cover_single (x:=P) Z real
  obtain ⟨pS,rs,rcs⟩ := cover_single (x:=p) Z real
  obtain ⟨X,ux,xc⟩ := extend_real_covers Z real rcov pcov
  obtain ⟨Y,uy,yc⟩ := extend_real_covers Z real pcs rcs
  obtain ⟨T,ut,ft,tf,to⟩ := extend_real_covers Z real xc yc
  have law u : M.mem u T ↔ (M.mem u Q ∨ M.mem u P) ∨ (u=P ∨ u=p) := by
    rw [ut,ux,uy,ps,rs]
  have rq : M.mem R Q := by
    obtain ⟨p₀,pair₀,tc₀⟩ := base
    exact tc₀.1 p₀ tc₀.2.1 R ((pair₀ R).mpr (.inr rfl))
  have qr : M.MemberSubset R Q := fun z rz => base.transitive R rq z rz
  have trans : M.TransitiveSet T := by
    intro y yt z zy
    apply (law _).mpr
    rcases (law _).mp yt with (yq|yp) | (rfl|rfl)
    · exact .inl (.inl (base.transitive y yq z zy))
    · exact .inl (.inl (qr z (pr y yp z zy)))
    · exact .inl (.inr zy)
    · exact ((pair _).mp zy).elim (fun e => .inr (.inl e)) (fun e => .inl (.inl (e.symm ▸ rq)))
  have st := tc.2.2 T trans ((law p).mpr (.inr (.inr rfl)))
  obtainₛ (point) F,hF,read := ⟪x ∈ R ↦ y ∈ S |
    (y ∈ S ∧ rd_entry0_sat_l(x,y,ft)) ∨ (y=p ∧ ¬(∃ v ∈ S, rd_entry0_sat_l(x,v,ft)))⟫ using I
  case value =>
    intro x _
    by_cases h : ∃ v, M.mem v S ∧ Rd_entry_d x v ft
    · obtain ⟨v,vs,xv⟩ := h
      exact ⟨v,vs,.inl ⟨vs,xv⟩,fun z t => t.elim (fun j => tf.1.2 _ _ _ xv j.2)
        (fun j => (j.2 ⟨v,vs,xv⟩).elim)⟩
    · exact ⟨p,tc.2.1,.inr ⟨rfl,h⟩,fun z t => t.elim
        (fun j => (h ⟨z,j⟩).elim) (fun j => j.1.symm)⟩
  refine ⟨F,hF,?_⟩
  intro z zs
  obtain ⟨x,xr,xz⟩ := to z (st z zs)
  exact ⟨x,xr,(read x z).mpr ⟨xr,.inl ⟨zs,xz⟩⟩⟩

end RealImages

end UltimateL.Intro.Remark44.Bounded
