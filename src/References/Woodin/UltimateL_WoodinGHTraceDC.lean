import UltimateL_WoodinGHTraceDCReplay

/-! Full dependent choice for the particular UB-trace model. The
argument needs neither choice on a powerset downstairs nor agreement
on arbitrary sequences of ordinals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open UltimateL.Sealing LargeCardinal Internal UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded
variable {N M : Structure.{0}} (W : N.Models ZF) (C : M.Models ZFC) (e : FullMap N M)
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R X Y B : N.Domain}

variable {L D T a : N.Domain}

include W C in
set_option maxHeartbeats 1500000 in
theorem gh_dc_chain_of_controls (hw : N.IsOmega w) (upper : M.IsOmega (e.map w))
    (closed : GhOmegaClosed e w L) (ax : N.mem a X) (control : GhControlled (N:=N) X T L D) :
    ∃ f, Dc_chain_d I w X T a f := by
  obtain ⟨F,h,ff,hf,first,step⟩ := gh_controlled_path W C e upper closed ax control
  obtain ⟨f,fn,zero,run⟩ := gh_replay_trace W hw ax control hf
  have im := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  let w' := e.map w
  let f' := e.map f
  have agrees : ∀ i, M.mem i w' → ∀ x, Rd_entry_d i x F → Rd_entry_d i x f' := by
    apply upper.induction (fun i => ∀ x, Rd_entry_d i x F → Rd_entry_d i x f')
    · obtainₛ Y,law := ⟪i ∈ w' | ∀ x, rd_entry0_sat_l(i,x,F) → rd_entry0_sat_l(i,x,f')⟫
      exact ⟨Y,law⟩
    · intro i empty x ix
      obtain ⟨o,oe,_⟩ := hw.1.1
      have eq := Z.1.eq_of_same_members i (e.map o) fun p => by
        apply iff_of_false (empty p)
        intro pe
        obtain ⟨q,qo,_⟩ := (e.full o p).mp pe
        exact oe q qo
      have xa := (fn0_function_l K ff).1.2 _ _ _ ix (first i empty)
      rw [eq,xa]
      exact (im o a f).mp (zero o oe)
    · intro i iw ih j succ y jy
      obtain ⟨u,uw,rfl⟩ := (e.full w i).mp iw
      obtain ⟨v,suv,_⟩ := hw.1.2 u uw
      have eq := Structure.SuccessorOf.eq Z.1 succ (image_successor_l (hEN:=Z.1) e.map e.inj e.full W.1 suv)
      subst j
      obtain ⟨x,xx,ix⟩ := ff.2.1 (e.map u) iw
      obtain ⟨b,_,rfl⟩ := (e.full X x).mp xx
      obtain ⟨c,_,rfl⟩ := (e.full X y).mp (ff.bound_l jy).2
      obtain ⟨s,_,us⟩ := hf.2.1 u uw
      have act := step u v b c s suv ix jy us
      exact (im v c f).mp (run u v b s c suv ((im u b f).mpr (ih _ ix)) us act)
  have match' i x (ix : Rd_entry_d i x f) : Rd_entry_d (e.map i) (e.map x) F := by
    have iw := e.mem.mpr (fn.bound_l ix).1
    obtain ⟨v,_,iv⟩ := ff.2.1 _ iw
    obtain ⟨b,_,rfl⟩ := (e.full X v).mp (ff.bound_l iv).2
    have eq := (fn0_function_l k fn).1.2 _ _ _ ((im i b f).mpr (agrees _ iw _ iv)) ix
    exact eq ▸ iv
  refine ⟨f,fn0_function_l k fn,zero,?_⟩
  intro i j x y suc ix jy
  obtain ⟨s,_,is'⟩ := hf.2.1 i (fn.bound_l ix).1
  exact (control.sound x s y (step i j x y s suc (match' _ _ ix) (match' _ _ jy) is')).2

theorem gh_trace_dc_of_seed {Γ S : N.Domain} (real : Baire_d I w R)
    (upper : Baire_d J (e.map w) (e.map R))
    (trace : ∀ A, M.MemberSubset A (e.map R) →
      (UniversalBaire (M:=M) (e.map w) (e.map R) A ↔ ∃ a, e.map a = A))
    (pow : N.IsPowerSetOf Γ R) (seed : Seed (M:=N) Γ R S) (all : ∀ x, La_d S x) :
    Dc_d I w := by
  obtain ⟨L,space⟩ := ZF.fseq_space_exists_l I W real.1 S
  have closed := gh_trace_seed_words_closed W C e real upper trace pow seed space
  intro X T a ax next
  obtain ⟨D,control⟩ := gh_controlled_relation W real.1 seed.transitive all space next
  exact gh_dc_chain_of_controls W C e real.1 upper.1 closed ax control

theorem gh_trace_dc {ω R Γ S : M.Domain} (real : Baire_d J ω R)
    (top : TopGamma (M:=M) ω R Γ) (tr : Trace (M:=M) R Γ) (t : Seed (M:=M) Γ R S) :
    let D := relativeModel Z S
    let V := la_model_zf_l S Z t.transitive
    ∀ v : D.Domain, D.IsOmega v → Dc_d (kp_pair_l (ZF.modelsKP V)) v := by
  intro D V v hv
  let j := la_inner_l Z t.transitive
  let m : FullMap D M := ⟨Subtype.val,j.inj,j.full⟩
  let U := t.real Z
  let A : D.Domain := ⟨Γ,t.contains_left Z⟩
  obtain ⟨v',small⟩ := Wadge.reflect_reals Z V j (r:=U) real
  obtain rfl : v = v' := hv.eq_l V.1 small.1
  obtain rfl : ω=m.map v := real.1.eq_l Z.1 (image_omega_kp_l m.map m.inj m.full V K hv)
  have big : Baire_d J (m.map v) (m.map U) := real
  obtain ⟨p,S',pr,tc,law⟩ := tr
  have seed' : Seed (M:=M) Γ R S' := ⟨p,fun x => (pr x).trans or_comm,tc⟩
  obtain rfl := t.unique Z seed'
  have closure B (br : M.MemberSubset B (m.map U)) :
      UniversalBaire (M:=M) (m.map v) (m.map U) B ↔ ∃ b, m.map b = B := by
    constructor
    · intro ub
      exact ⟨⟨B,((law B).mp ((top B).mpr ⟨br,ub⟩)).2⟩,rfl⟩
    · rintro ⟨b,rfl⟩
      exact ((top _).mp ((law _).mpr ⟨br,b.property⟩)).2
  have pow : D.IsPowerSetOf A U := by
    intro b
    have sub := image_subset_iff_l m.map m.inj m.full (a:=b) (b:=U)
    exact ⟨fun ba => sub.mp ((law _).mp ba).1,fun h => (law _).mpr ⟨sub.mpr h,b.property⟩⟩
  obtain ⟨s,hs⟩ := seed_exists V A U
  apply gh_trace_dc_of_seed V C m small big closure pow hs
  have eqs : s.val = S := (hs.image Z V j).unique Z t
  have id : s = (⟨S,la_seed_l S (ZF.models_kpi_l Z)⟩ : D.Domain) := Subtype.ext eqs
  rw [id]
  exact la_model_all_l Z t.transitive

#print axioms gh_dc_chain_of_controls
#print axioms gh_trace_dc_of_seed
#print axioms gh_trace_dc
end UltimateL.Intro.RankMarker
