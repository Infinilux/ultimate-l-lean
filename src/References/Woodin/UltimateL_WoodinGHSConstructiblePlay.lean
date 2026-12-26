import UltimateL_WoodinGHSConstructibleDegrees
import UltimateL_Intro_GameBattle
import YesMetaZFC.Model.Forcing.Ground.TreeShift
import YesMetaZFC.SetTheory.Descriptive.Game.GameWitness

/-! Building the actual play inside L[S,y] from a winning strategy's
real code in L[S,y]. A fixed constructible turn schedule recovers y
from the play real, in the opposite Jensen class. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive LargeCardinal
open UltimateL.Sealing UltimateL.Intro.Wadge
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k

private theorem s_common_embed {S y T U : M.Domain}
    (t : Seed (M:=M) S S T) (u : Seed (M:=M) S y U) :
    ∃ e : FullMap (relativeModel Z T) (relativeModel Z U), ∀ a, (e.map a).val = a.val := by
  let W := la_model_zf_l U Z u.transitive
  let s : (relativeModel Z U).Domain := ⟨S,(gh_s_seed_names Z u).1⟩
  let j := la_inner_l Z u.transitive
  obtain ⟨T₀,t₀⟩ := seed_exists W s s
  have eq : T = T₀.val := t.unique Z (t₀.image Z W j)
  obtain ⟨f,cls,comm⟩ := nested_jensen Z W j t.transitive T₀ (fun _ => by rw [eq])
  exact ⟨⟨f,cls.inj,cls.full⟩,comm⟩

private structure SConeGame (Z : M.Models ZF) (w T E V L H : M.Domain) : Prop where
  turns : Turns Z w L H
  finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w T
  numbers : Gs_number_d (kp_pair_l (ZF.modelsKP Z)) w T E
  parity : Gs_parity_d (M:=M) w V

private theorem s_game_exists {w : M.Domain} (hw : M.IsOmega w) :
    ∃ T E V L H, SConeGame Z w T E V L H := by
  obtain ⟨T,finite⟩ := ZF.fseq_space_exists_l J Z hw w
  obtain ⟨E,V,number,_,parity⟩ := gs_setup_l J Z hw finite
  obtain ⟨L,H,turn⟩ := turns_exist Z hw
  exact ⟨T,E,V,L,H,turn,finite,number,(gs_parity_iff_l Z hw).mpr parity⟩

variable (e : FullMap N M)

include Z W in
private theorem s_fn_image {a b f : N.Domain} :
    Fn0_d a b f ↔ Fn0_d (e.map a) (e.map b) (e.map f) := by
  let ρ : Env N 3 := ⟨fun i => [a,b,f].get i,fun _ => a⟩
  exact (fn0_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l e.map e.inj e.full (fn0_delta_l ..) ρ).trans
      (fn0_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)))

private theorem s_game_image {w T E V L H : N.Domain} (h : SConeGame W w T E V L H) :
    SConeGame Z (e.map w) (e.map T) (e.map E) (e.map V) (e.map L) (e.map H) := by
  have hw := image_omega_kp_l e.map e.inj e.full W K h.turns.hw
  have parity : Gs_parity_d (M:=M) (e.map w) (e.map V) := by
    let ρ : Env N 2 := ⟨fun i => [w,V].get i,fun _ => w⟩
    exact (gs_parity_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1)).mp
      ((delta0_image_l e.map e.inj e.full (gs_parity_delta_l ..) ρ).mp
        ((gs_parity_sat_l W.1 ρ (.bound 0) (.bound 1)).mpr h.parity))
  have ev n (nw : N.mem n w) : Gm_even_d J (e.map w) (e.map n) ↔ Gm_even_d I w n :=
    ((gs_parity_iff_l Z hw).mp parity (e.map n) (e.mem.mpr nw)).symm.trans
      (e.mem.trans ((gs_parity_iff_l W h.turns.hw).mp h.parity n nw))
  let left := h.turns.left.1
  let right := h.turns.right.1
  let lr := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full h.turns.left
  let rr := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full h.turns.right
  refine ⟨⟨hw,lr,rr,?_,?_,?_,?_,?_⟩,image_fseq_l W Z e.map e.inj e.full h.turns.hw hw h.finite,
    Gs_number_d.image_l W Z e.map e.inj e.full h.turns.hw h.numbers,parity⟩
  · intro a b ab
    obtain ⟨i,n,in',rfl,rfl⟩ := (image_entries_l e.map e.full left.1.1 a b).mp ab
    exact (ev n (left.output_mem_of_pairMember in')).mpr (h.turns.even i n in')
  · intro a b ab
    obtain ⟨i,n,in',rfl,rfl⟩ := (image_entries_l e.map e.full right.1.1 a b).mp ab
    exact (not_congr (ev n (right.output_mem_of_pairMember in'))).mpr (h.turns.odd i n in')
  · intro a b ab
    obtain ⟨i,n,in',rfl,rfl⟩ := (image_entries_l e.map e.full left.1.1 a b).mp ab
    exact (h.turns.lowL i n in').elim (fun h => .inl (congrArg e.map h)) (fun h => .inr (e.mem.mpr h))
  · intro a b ab
    obtain ⟨i,n,in',rfl,rfl⟩ := (image_entries_l e.map e.full right.1.1 a b).mp ab
    exact e.mem.mpr (h.turns.lowH i n in')
  · intro b bw
    obtain ⟨n,nw,rfl⟩ := (e.full w b).mp bw
    obtain ⟨i,iw,hit⟩ := h.turns.cover n nw
    exact ⟨e.map i,e.mem.mpr iw,hit.elim
      (fun h => .inl ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 i n L).mp h))
      (fun h => .inr ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 i n H).mp h))⟩

private theorem s_re_image {w E x y : N.Domain}
    (Ef : N.IsSetFunctionFromTo I E w w) (xf : N.IsSetFunctionFromTo I x w w)
    (yf : N.IsSetFunctionFromTo I y w w) (p : Re_d I E x y) :
    Re_d J (e.map E) (e.map x) (e.map y) := by
  let ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  have yf' := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full yf
  refine ⟨yf'.1.1,?_⟩
  intro i a
  constructor
  · intro ia
    obtain ⟨i',a',h,rfl,rfl⟩ := (image_entries_l e.map e.full yf.1.1 i a).mp ia
    obtain ⟨n,in',na⟩ := (p.2 i' a').mp h
    exact ⟨e.map n,(ent i' n E).mp in',(ent n a' x).mp na⟩
  · rintro ⟨n,in',na⟩
    obtain ⟨i',n',ih,rfl,rfl⟩ := (image_entries_l e.map e.full Ef.1.1 i n).mp in'
    obtain ⟨n'',a',nh,en,rfl⟩ := (image_entries_l e.map e.full xf.1.1 (e.map n') a).mp na
    have eqn : n'' = n' := e.inj en
    subst n''
    exact (ent i' a' y).mp ((p.2 i' a').mpr ⟨n',ih,nh⟩)

include Z W in
private theorem s_coded_follows_image (p : Bool) {w T E V c r : N.Domain}
    (h : Gs_follows_d p w T E V c r) :
    Gs_follows_d p (e.map w) (e.map T) (e.map E) (e.map V) (e.map c) (e.map r) := by
  let ρ : Env N 6 := ⟨fun i => [w,T,E,V,c,r].get i,fun _ => w⟩
  exact (gs_follows_sat_l Z.1 p (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5)).mp
    ((delta0_image_l e.map e.inj e.full (gs_follows_delta_l ..) ρ).mp
      ((gs_follows_sat_l W.1 p ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr h))

theorem gh_s_subsequence {S B w E r y : M.Domain}
    (base : Seed (M:=M) S S B) (hw : M.IsOmega w) (EB : La_d B E)
    (Ef : M.IsSetFunctionFromTo J E w w) (rf : M.IsSetFunctionFromTo J r w w)
    (ry : Re_d J E r y) : GhSIn S r y := by
  obtain ⟨A,a⟩ := seed_exists Z S r
  let A₀ := relativeModel Z A
  let ZA := la_model_zf_l A Z a.transitive
  let j := la_inner_l Z a.transitive
  let e : FullMap A₀ M := ⟨Subtype.val,j.inj,j.full⟩
  let ω : A₀.Domain := ⟨w,la_ordinal_l A (ZF.models_kpi_l Z) a.transitive (hw.isOrdinal K)⟩
  let r' : A₀.Domain := ⟨r,(gh_s_seed_names Z a).2⟩
  let E' : A₀.Domain := ⟨E,gh_s_common_mem Z base a EB⟩
  let I := kp_pair_l (ZF.modelsKP ZA)
  have ef := fn0_function_l (ZF.modelsKP ZA)
    ((s_fn_image Z ZA e (a:=ω) (b:=ω) (f:=E')).mpr (fn0_of_function_l K Ef))
  have ff := fn0_function_l (ZF.modelsKP ZA)
    ((s_fn_image Z ZA e (a:=ω) (b:=ω) (f:=r')).mpr (fn0_of_function_l K rf))
  obtain ⟨y',yf,read⟩ := re_exists_l I ZA ef ff
  have eq : y'.val = y := re_unique_l J Z.1 (s_re_image Z ZA e ef ff yf read) ry
  exact (gh_s_in_iff Z a).mpr (eq ▸ y'.property)

private theorem s_make_play {w T E V L H c y : M.Domain} (g : SConeGame Z w T E V L H)
    (cf : M.IsSetFunctionFromTo J c w w) (yf : M.IsSetFunctionFromTo J y w w) (p : Bool) :
    ∃ r, M.IsSetFunctionFromTo J r w w ∧ Gs_follows_d p w T E V c r ∧
      Re_d J (if p then H else L) r y := by
  obtain ⟨σ,decode⟩ := gs_decode_l J Z g.numbers.function.1 cf
  obtain ⟨b,bf,bl,bh⟩ := g.turns.join yf yf
  obtain ⟨r,rf,rwin,play⟩ := battle Z p g.turns.hw g.finite decode.1 bf
  have follows := (gs_follows_iff_l K p g.turns.hw g.finite g.numbers.function.1
    ((gs_parity_iff_l Z g.turns.hw).mp g.parity) decode rf).mpr rwin
  refine ⟨r,rf,follows,?_⟩
  cases p with
  | true =>
    apply restrict_by (Z:=Z) g.turns.right.1 rf yf
    intro i n d in' id'
    obtain ⟨m,im,md⟩ := (bh.2 i d).mp id'
    obtain rfl := g.turns.right.1.1.2 i n m in' im
    exact play n (g.turns.right.1.output_mem_of_pairMember in') (g.turns.odd i n in') d md
  | false =>
    apply restrict_by (Z:=Z) g.turns.left.1 rf yf
    intro i n d in' id'
    obtain ⟨m,im,md⟩ := (bl.2 i d).mp id'
    obtain rfl := g.turns.left.1.1.2 i n m in' im
    exact play n (g.turns.left.1.output_mem_of_pairMember in') (g.turns.even i n in') d md

set_option maxHeartbeats 1000000 in
private theorem s_actual_play {S B R c y : M.Domain} (base : Seed (M:=M) S S B)
    {w T E V L H : (relativeModel Z B).Domain}
    (g : SConeGame (la_model_zf_l B Z base.transitive) w T E V L H)
    (real : Baire_d J w.val R) (cr : M.mem c R) (yr : M.mem y R)
    (cy : GhSIn S y c) (p : Bool) :
    ∃ r, M.mem r R ∧ GhSIn S y r ∧ GhSIn S r y ∧
      Gs_follows_d p w.val T.val E.val V.val c r := by
  obtain ⟨A,a⟩ := seed_exists Z S y
  let ZA := la_model_zf_l A Z a.transitive
  let W := la_model_zf_l B Z base.transitive
  obtain ⟨f,comm⟩ := s_common_embed Z base a
  let j := la_inner_l Z a.transitive
  let e : FullMap (relativeModel Z A) M := ⟨Subtype.val,j.inj,j.full⟩
  let I := kp_pair_l (ZF.modelsKP ZA)
  let c' : (relativeModel Z A).Domain := ⟨c,(gh_s_in_iff Z a).mp cy⟩
  let y' : (relativeModel Z A).Domain := ⟨y,(gh_s_seed_names Z a).2⟩
  let ω := f.map w
  have gv := s_game_image ZA W f g
  have pull {x : (relativeModel Z A).Domain}
      (xr : M.mem x.val R) : (relativeModel Z A).IsSetFunctionFromTo I x ω ω := by
    apply fn0_function_l (ZF.modelsKP ZA)
    apply (s_fn_image Z ZA e (a:=ω) (b:=ω) (f:=x)).mpr
    change Fn0_d (f.map w).val (f.map w).val x.val
    rw [comm w]
    exact fn0_of_function_l K ((real.2 x.val).mp xr)
  have yf := pull (x:=y') yr
  obtain ⟨r,rf,follows,recover⟩ := s_make_play ZA gv (pull (x:=c') cr) yf p
  have rf' : M.IsSetFunctionFromTo J r.val w.val w.val := by
    have rf₀ := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full rf
    change M.IsSetFunctionFromTo J r.val (f.map w).val (f.map w).val at rf₀
    simpa only [comm w] using rf₀
  have follows' : Gs_follows_d p w.val T.val E.val V.val c r.val := by
    have h := s_coded_follows_image Z ZA e p follows
    change Gs_follows_d p (f.map w).val (f.map T).val (f.map E).val (f.map V).val c r.val at h
    simpa only [comm w,comm T,comm E,comm V] using h
  refine ⟨r.val,(real.2 r.val).mpr rf',(gh_s_in_iff Z a).mpr r.property,?_,follows'⟩
  cases p with
  | true =>
    have re := s_re_image Z ZA e gv.turns.right.1 rf yf recover
    have ef := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full gv.turns.right.1
    change Re_d J (f.map H).val r.val y at re
    change M.IsSetFunctionFromTo J (f.map H).val (f.map w).val (f.map w).val at ef
    rw [comm H] at re
    rw [comm H,comm w] at ef
    exact gh_s_subsequence Z base real.1 H.property ef rf' re
  | false =>
    have re := s_re_image Z ZA e gv.turns.left.1 rf yf recover
    have ef := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full gv.turns.left.1
    change Re_d J (f.map L).val r.val y at re
    change M.IsSetFunctionFromTo J (f.map L).val (f.map w).val (f.map w).val at ef
    rw [comm L] at re
    rw [comm L,comm w] at ef
    exact gh_s_subsequence Z base real.1 L.property ef rf' re

/-- AD decides any payoff that depends only on the actual relative
constructibility degree: it or its complement contains a true S-cone. -/
theorem gh_s_degree_dichotomy {w R D S A : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (deg : GhSDegrees S R D) :
    ∃ c, M.mem c R ∧ ∃ b : Prop, ∀ X, M.mem X D → M.mem c X → (M.mem X A ↔ b) := by
  obtain ⟨B,base⟩ := seed_exists Z S S
  let W := la_model_zf_l B Z base.transitive
  let j := la_inner_l Z base.transitive
  let e : FullMap (relativeModel Z B) M := ⟨Subtype.val,j.inj,j.full⟩
  obtain ⟨ω,hw⟩ := ZF.exists_omega W
  have eq : ω.val = w := KP.kp_omega_image_eq_l (ZF.modelsKP W) K e.map e.inj e.full hw real.1
  have real' : Baire_d J ω.val R := eq.symm ▸ real
  obtain ⟨T,E,V,L,H,g⟩ := s_game_exists W hw
  have outer := s_game_image Z W e g
  obtainₛ P,read := ⟪r ∈ R | ∃ X ∈ A, GhSDegree(S,R,r,X)⟫
  have native := (ad_iff_l J Z.1 real' outer.finite).mp ad P (fun r rp => ((read r).mp rp).1)
  have clock := (gs_parity_iff_l Z real'.1).mp outer.parity
  have coded := (gs_det_iff_l Z real' outer.finite outer.numbers.function clock).mp native
  have run (p : Bool) {c : M.Domain} (cr : M.mem c R) (win : Gs_win_d p ω.val R T.val E.val V.val P c) :
      ∀ X, M.mem X D → M.mem c X → (if p then M.mem X A else ¬ M.mem X A) := by
    intro X xd cx
    obtain ⟨y,yr,hx⟩ := (deg X).mp xd
    obtain ⟨r,rr,ry,yr',follows⟩ := s_actual_play Z base g real' cr yr ((hx c).mp cx).2 p
    have outcome := win r rr follows
    have payoff : M.mem r P ↔ M.mem X A := by
      constructor
      · intro rp
        obtain ⟨_,Y,ya,hy⟩ := (read r).mp rp
        exact ((gh_s_degree_same_iff Z yr rr hx hy).mpr ⟨ry,yr'⟩).symm ▸ ya
      · intro xa
        obtain ⟨Y,hy⟩ := gh_s_degree_exists Z S R r
        exact (read r).mpr ⟨rr,Y,((gh_s_degree_same_iff Z yr rr hx hy).mpr ⟨ry,yr'⟩) ▸ xa,hy⟩
    cases p with
    | true => exact payoff.mp outcome
    | false => exact fun xa => outcome (payoff.mpr xa)
  rcases coded with ⟨c,cr,h⟩ | ⟨c,cr,h⟩
  · exact ⟨c,cr,True,fun X xd cx => iff_true_intro (run true cr h X xd cx)⟩
  · exact ⟨c,cr,False,fun X xd cx => iff_false_intro (run false cr h X xd cx)⟩

#print axioms gh_s_degree_dichotomy
end UltimateL.Intro.RankMarker
