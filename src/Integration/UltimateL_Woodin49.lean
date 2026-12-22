import UltimateL_ResidualLift

/-! # Woodin 4.9(2) and the trace assertion of Poveda 3.7 -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open UltimateL.Sealing.Levy
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs C

variable (c : Context.{u}) (w : Window c)
local_alias "Z₀" => ZFC.models_zf_l c.C
local_alias "I₀" => pairs c.C

/-- Pass from club correctness for bounded names to a residual decision
inside any prescribed nonempty open set. -/
theorem club_local {R A X T g : c.M.Domain} (real : Baire_d I₀ c.w R)
    (read : ClubRead c w R A) (small : c.M.mem T w.V)
    (top : Topology (M := c.M) X T) (cont : Continuous (M := c.M) c.w R X T g) :
    LocallyDecided (M := c.M) c.w R A X T g := by
  intro O ho ne
  obtain ⟨B,E,opens⟩ := open_poset Z₀ top
  obtain ⟨κ,α,card,size,succ,ad⟩ := open_coordinate c w small opens
  have oa := KP.successor_isOrdinal (ZF.modelsKP Z₀) card.1.1 succ
  obtain ⟨F,U',space,o,order⟩ := fseq_collapse_order_l Z₀ c.omega κ
  obtain ⟨x,hx⟩ := ne
  obtain ⟨P',S',a,σ,prod,ds,ha,map,mx⟩ :=
    open_map c.C c.count c.omega card space o order opens size ⟨x,top.1.2.1 O ho x hx⟩
  obtain ⟨Y,P,U,low⟩ := levy_exists Z₀ c.w α
  obtain ⟨u,π,hu,lev⟩ := levy_map c.C c.count c.omega card space o order succ low
  obtain ⟨L,lab⟩ := labels_exist c.C opens prod ds o ha map mx low hu lev
  obtain ⟨b,V,bv,vo⟩ := lab.start O ((opens.carrier _).mpr ⟨ho,x,hx⟩)
  have hb := lab.bounds _ _ bv
  obtain ⟨K,k⟩ := ZF.exists_cartesianProduct Z₀ I₀ c.w c.w
  obtain ⟨D,digit⟩ := digits_exist c.C P K L R g
  obtain ⟨β,J,Q,S,p,W,Y',f,d,ab,_,high,hp,bp,_,incl,_,_,fn,correct⟩ :=
    read α Y P U low ad K k D (fun t z h => ((digit t z).mp h).1) b hb.1
  obtain ⟨H,large,project⟩ := extend_labels c.C low high oa ab c.omega lab hu
  obtain ⟨q,V',qv,pq⟩ := large.dense _ hp (fun y h => bp y (hb.2.2 y h))
  obtain ⟨t,tv,tq⟩ := project _ _ qv
  obtain ⟨y,yv,yv'⟩ := lab.compatible _ _ _ _ bv tv
    (common_front c.C low high oa hb.1 (lab.bounds _ _ tv).1 (large.bounds _ _ qv).1
      (fun z h => pq z (bp z h)) tq)
  obtain ⟨N,hn,_,nv,nv'⟩ := opens.common hb.2.1 (large.bounds _ _ qv).2.1 yv yv'
  obtain ⟨p₀,V₀,start,qp,vn⟩ := large.move _ _ qv N hn ((opens.order _ _).mp nv').2.2
  have bd := large.bounds _ _ start
  have openV := (opens.carrier _).mp bd.2.1
  have bq := initial_carrier c.C low high ab b hb.1
  obtain ⟨e,empty,_⟩ := c.omega.1.1
  obtain ⟨A₁,s₁,f₁,_,b₁⟩ := finite_add c.C c.omega (fun z h => (empty z h).elim)
    (ZF.finite_empty_l I₀ Z₀ c.omega empty) (incl _ bq)
  obtain ⟨A₂,s₂,f₂,a₂,p₂⟩ := finite_add c.C c.omega s₁ f₁ (incl _ hp)
  obtain ⟨A₀,sub,fin,a₀,p₀a⟩ := finite_add c.C c.omega s₂ f₂ (incl _ bd.1)
  have play : CollapseResponses c.C c.w W Q S f K D R g B H :=
    fun _ _ _ _ _ => run_round c.C c.omega low high real opens cont lab digit ab k incl fn large project
  obtain ⟨τ,rest,top'⟩ := restrict_open c.C top openV.1
  obtain ⟨states,opens',steps,r,board⟩ := board_exists c.C c.omega opens large play sub fin p₀a start rest
  obtain ⟨tree,lv⟩ := levels_exists c.C top' board.arena c.omega
  obtain ⟨seq,dense,hits⟩ := sequence_exists Z₀ top' board.arena lv
  obtain ⟨seq',dense',res⟩ := lift_residual c.C top openV.1 rest dense
  have vx := opens.subset bd.2.1
  refine ⟨V₀,seq',openV.1,openV.2,fun z h => vo z (((opens.order _ _).mp nv).2.2 z (vn z h)),
    vx,dense',?_⟩
  have decide z (hz : c.M.mem z V₀) (good : ResidualPoint (M := c.M) c.w T seq' z) :
      polarity d (Preimage (M := c.M) R A g z) := by
    obtain ⟨thread,th⟩ := thread_exists Z₀ lv (hits z (res z hz good))
    obtain ⟨a',b',path⟩ := path_exists c.C c.omega board th
    obtain ⟨M',mw,cnt,cl,cover⟩ := closed_union c.C c.omega path
    obtain ⟨v,hr,zv⟩ := cont.1.2.1 z (vx z hz)
    obtain ⟨G,frag,seed,ev⟩ := path_read c.C c.omega path high cover low real opens cont lab digit
      oa k (vx z hz) hr zv
    have sign := correct M' mw cnt cl G v frag
      (seed b (a₀ b (a₂ b b₁)) bq (fun i h => qp i (pq i (bp i h))))
      (seed p (a₀ p p₂) hp (fun i h => qp i (pq i h))) hr ev
    cases d with
    | true => exact ⟨v,hr,zv,sign⟩
    | false =>
      rintro ⟨v',hr',zv',va⟩
      exact sign ((cont.1.2.2 z (vx z hz) v' hr' v hr zv' zv) ▸ va)
  cases d with
  | true => exact .inl decide
  | false => exact .inr decide

open InnerModel.Relative

theorem trace_in_context : c.M.SatisfiesSentence traceSentence := by
  obtain ⟨w'⟩ := window_exists c c.woodin
  obtain ⟨R,real⟩ := baire_exists_l I₀ Z₀ c.omega
  obtain ⟨Γ,good⟩ := topGamma_exists Z₀ c.w R
  obtain ⟨S,s⟩ := seed_exists Z₀ Γ R
  apply (trace_iff Z₀ real good).mpr
  apply (trace_iff_small c real good s w'.rank).mpr
  intro b hb a sel X _ T ht f _ top cont
  exact local_certificate c.C c.omega top
    (club_local c w' real (selected_club_read c w' real good s b hb a sel) ht top cont)

theorem woodin49 : Derives ZFC weakSentence :=
  derives_iff_ground.mpr trace_in_context

theorem local_derivation : Derives ZFC localSentence :=
  derives_iff_local.mp woodin49

theorem trace_tests : TraceTests.{u} := traceTests_of_woodin49 woodin49

theorem poveda37 {ω δ R Γ : M.Domain} (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (real : Baire_d I ω R) (good : TopGamma (M := M) ω R Γ) : Trace R Γ :=
  theorem37_of_woodin49 woodin49 C sc pc real good


/-- Section 3.7 as a derivation in the membership language. -/
theorem poveda37_derivation :
    Derives (withWoodins supercompactSentence) traceSentence :=
  derives_iff_trace.mp woodin49

end UltimateL.Intro.WeakCollapse
