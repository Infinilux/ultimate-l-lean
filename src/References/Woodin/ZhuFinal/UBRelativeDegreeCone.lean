import UBRelativeDegreeSeed
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

theorem function_down (W : N.Models ZF) (e : FullMap N M) {a b f : N.Domain}
    (fn : M.IsSetFunctionFromTo J (e.map f) (e.map a) (e.map b)) :
    N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP W)) f a b := by
  let ρ : Env N 3 := ⟨fun n => [a,b,f].get n,fun _ => f⟩
  exact fn0_function_l (ZF.modelsKP W) ((fn0_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
    ((delta0_image_l e.map e.inj e.full (fn0_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ).mpr
    ((fn0_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)).mpr
      (fn0_of_function_l (ZF.modelsKP Z) fn))))

/-- One and the same clock belongs to every relative real universe. -/
theorem relative_clock {S w : M.Domain} (hw : M.IsOmega w) :
    ∃ L H, Turns Z w L H ∧ ∀ y T (seed : Seed (M:=M) S y T),
      let W := la_model_zf_l T Z seed.transitive
      ∃ v l h : (relativeModel Z T).Domain,
        v.val=w ∧ l.val=L ∧ h.val=H ∧ Turns W v l h := by
  obtain ⟨B,base⟩ := seed_exists Z S S
  let W := la_model_zf_l B Z base.transitive
  let e : FullMap (relativeModel Z B) M := ⟨Subtype.val,(la_inner_l Z base.transitive).inj,(la_inner_l Z base.transitive).full⟩
  obtain ⟨v,vw⟩ := ZF.exists_omega W
  have eq : v.val=w := (hw.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) vw)).symm
  obtain ⟨L,H,turn⟩ := turns_exist W vw
  refine ⟨L.val,H.val,eq ▸ turns_image Z W e turn,?_⟩
  intro y T t U
  obtain ⟨j,comm⟩ := relative_mono_map Z base (t.contains_left Z) (t.contains_left Z) t.transitive
  exact ⟨j.map v,j.map L,j.map H,(comm v).trans eq,comm L,comm H,turns_image U W j turn⟩

/-- Real computed by a fixed natural reindexing in L(S,r) belongs to that
same relative model. The resulting real need not be in every real model. -/
theorem rel_le_reindex {w S r x L : M.Domain} (hw : M.IsOmega w)
    (rf : M.IsSetFunctionFromTo J r w w) (lf : M.IsSetFunctionFromTo J L w w)
    (read : Re_d J L r x) (member : RelLe S L r) : RelLe S x r := by
  obtain ⟨T,t⟩ := seed_exists Z S r
  let U := la_model_zf_l T Z t.transitive
  let e : FullMap (relativeModel Z T) M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let r' : (relativeModel Z T).Domain := ⟨r,t.contains_right Z⟩
  let L' : (relativeModel Z T).Domain := ⟨L,(rel_le_seed Z t).mp member⟩
  obtain ⟨v,vw⟩ := ZF.exists_omega U
  have eq : e.map v=w := (hw.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full U (ZF.modelsKP Z) vw)).symm
  have rmap : M.IsSetFunctionFromTo J (e.map r') (e.map v) (e.map v) := by
    rw [eq]; exact rf
  have lmap : M.IsSetFunctionFromTo J (e.map L') (e.map v) (e.map v) := by
    rw [eq]; exact lf
  have ri := function_down Z U e rmap
  have li := function_down Z U e lmap
  obtain ⟨u,uf,law⟩ := re_exists_l (kp_pair_l (ZF.modelsKP U)) U li ri
  have read' := re_image Z U e li ri law
  exact (rel_le_seed Z t).mpr ((re_unique_l J Z.1 read' read) ▸ u.property)

set_option maxHeartbeats 1500000 in
/-- Every winning strategy with real code c can play against any x
above c in its relative constructibility degree, retaining x's degree. -/
theorem relative_play {S w R T E σ c x L H : M.Domain}
    (real : Baire_d J w R) (space : Fseq_space_d J w w T)
    (num : Gs_number_d J w T E) (cr : M.mem c R) (xr : M.mem x R)
    (decode : Gs_decode_d J w T E c σ) (above : RelLe S c x)
    (clock : Turns Z w L H)
    (uniform : ∀ y A (seed : Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,
        v.val=w ∧ l.val=L ∧ h.val=H ∧ Turns W v l h)
    (b : Bool) :
    ∃ r,M.mem r R ∧ RelLe S r x ∧ RelLe S x r ∧ Gm_follows_d J b w σ r := by
  obtain ⟨A,seed⟩ := seed_exists Z S x
  let U := la_model_zf_l A Z seed.transitive
  let I := kp_pair_l (ZF.modelsKP U)
  let e : FullMap (relativeModel Z A) M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let c' : (relativeModel Z A).Domain := ⟨c,(rel_le_seed Z seed).mp above⟩
  let x' : (relativeModel Z A).Domain := ⟨x,seed.contains_right Z⟩
  obtain ⟨v,l,h,ev,el,eh,tt⟩ := uniform x A seed
  have xc : M.IsSetFunctionFromTo J (e.map x') (e.map v) (e.map v) := by rw [show e.map v=w from ev]; exact (real.2 x).mp xr
  have cc : M.IsSetFunctionFromTo J (e.map c') (e.map v) (e.map v) := by rw [show e.map v=w from ev]; exact (real.2 c).mp cr
  have xf := function_down Z U e xc
  have cf := function_down Z U e cc
  obtain ⟨σ',eq⟩ := strategy_from_real Z U e tt.hw ev space num cf decode
  obtain ⟨F,ff⟩ := ZF.fseq_space_exists_l I U tt.hw v
  have fEq : e.map F=T := Z.1.eq_of_same_members _ _ fun s =>
    ((finite_natural_space_image Z U e tt.hw ff s).trans (ev.symm ▸ space s).symm)
  have sig : M.IsSetFunctionFromTo J (e.map σ') (e.map F) (e.map v) := by rw [eq,fEq,show e.map v=w from ev]; exact decode.1
  have sig' := function_down Z U e sig
  obtain ⟨z,zf,zl,zh⟩ := tt.join xf xf
  obtain ⟨r,rf,follow,opp⟩ := battle U b tt.hw ff sig' zf
  have funr := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full rf
  have rr : M.mem r.val R := (real.2 r.val).mpr (ev ▸ funr)
  have bigfollow := follows_image Z U e tt.hw rf follow
  rw [eq,show e.map v=w from ev] at bigfollow
  refine ⟨r.val,rr,(rel_le_seed Z seed).mpr r.property,?_,bigfollow⟩
  obtain ⟨B,br⟩ := seed_exists Z S r.val
  obtain ⟨u,ll,hh,_,ell,ehh,_⟩ := uniform r.val B br
  cases b with
  | true =>
    have read : Re_d I h r x' := restrict_by (Z:=U) tt.right.1 rf xf (fun i n a in' ia => by
      obtain ⟨j,ij,ja⟩ := (zh.2 i a).mp ia
      obtain rfl := tt.right.1.1.2 i n j in' ij
      exact opp n (tt.right.1.output_mem_of_pairMember in') (tt.odd i n in') a ja)
    have moved := re_image Z U e tt.right.1 rf read
    rw [show e.map h=H from eh] at moved
    exact rel_le_reindex Z real.1 ((real.2 r.val).mp rr) clock.right.1 moved
      ((rel_le_seed Z br).mpr (ehh ▸ hh.property))
  | false =>
    have read : Re_d I l r x' := restrict_by (Z:=U) tt.left.1 rf xf (fun i n a in' ia => by
      obtain ⟨j,ij,ja⟩ := (zl.2 i a).mp ia
      obtain rfl := tt.left.1.1.2 i n j in' ij
      exact opp n (tt.left.1.output_mem_of_pairMember in') (tt.even i n in') a ja)
    have moved := re_image Z U e tt.left.1 rf read
    rw [show e.map l=L from el] at moved
    exact rel_le_reindex Z real.1 ((real.2 r.val).mp rr) clock.left.1 moved
      ((rel_le_seed Z br).mpr (ell ▸ ll.property))

theorem relative_cone_dichotomy {w R S A : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (sub : M.MemberSubset A R)
    (inv : ∀ x y,M.mem x R → M.mem y R → RelLe S x y → RelLe S y x → (M.mem x A ↔ M.mem y A)) :
    ∃ c,M.mem c R ∧
      ((∀ x,M.mem x R → RelLe S c x → M.mem x A) ∨
       (∀ x,M.mem x R → RelLe S c x → ¬ M.mem x A)) := by
  obtain ⟨T,space⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨E,num⟩ := gs_number_exists_l J Z real.1 space
  obtain ⟨L,H,clock,uniform⟩ := relative_clock Z (S:=S) real.1
  rcases (ad_iff_l J Z.1 real space).mp ad A sub with ⟨σ,sf,win⟩|⟨σ,sf,win⟩
  · obtain ⟨c,cr,dec⟩ := gs_encode_l J Z real num.function sf
    refine ⟨c,cr,.inl ?_⟩
    intro x xr above
    obtain ⟨r,rr,rx,xr',follow⟩ := relative_play Z real space num cr xr dec above clock uniform true
    exact (inv x r xr rr xr' rx).mpr (win r rr follow)
  · obtain ⟨c,cr,dec⟩ := gs_encode_l J Z real num.function sf
    refine ⟨c,cr,.inr ?_⟩
    intro x xr above
    obtain ⟨r,rr,rx,xr',follow⟩ := relative_play Z real space num cr xr dec above clock uniform false
    exact fun h => win r rr follow ((inv x r xr rr xr' rx).mp h)

#print axioms relative_clock
#print axioms relative_play
#print axioms relative_cone_dichotomy
end UltimateL.HODSeat.RelativeDegree
