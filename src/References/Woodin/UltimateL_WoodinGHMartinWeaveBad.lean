import UltimateL_WoodinGHMartinRoutedCut
import UltimateL_WoodinGHMartinLexDual

/-! The actual losing-code half of the Martin amalgamation. Pull the
least dual witness back along its unique real lane. The original bad
ordinal path stays fixed; the input-first cut is unchanged on a weak
lane or strictly shifted on the right lane. Finally minimize in the
source fiber at its own first exit. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal LargeCardinal
open UltimateL.Intro.WeakCollapse UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_ms_choose_left_witness {w δ Q H T x : M.Domain} (hw : M.IsOmega w) (ord : M.IsOrdinal δ)
    (pair : M.IsCartesianProduct J Q w δ) (space : Fseq_space_d J w Q H)
    (hit : Tp_projection_d J w w Q H T x) :
    ∃ r, GhMSLeftWitness Z w δ Q H T x r ∧ GhPlayBranch (M:=M) w δ Q T x r := by
  obtain ⟨p,left⟩ := gh_chart_leftmost_exists Z hw ord pair space hit
  have pf := fn0_of_function_l K left.1.1
  obtain ⟨c,r,cf,rf,z⟩ := gh_unpack Z pair pf
  have eq : c=x := gh_path_left_eq Z (gh_path_left Z cf rf z) left.1.2.2
  subst c
  exact ⟨r,⟨p,left,gh_path_right Z cf rf z⟩,
    (gh_martin_play_zip_iff Z hw pair space cf rf pf z).mpr left.1.2.1⟩

private theorem ms_same_left {w δ Q H T x r r' : M.Domain}
    (hw : M.IsOmega w) (ord : M.IsOrdinal δ) (pair : M.IsCartesianProduct J Q w δ)
    (a : GhMSLeftWitness Z w δ Q H T x r) (b : GhMSLeftWitness Z w δ Q H T x r') : r=r' := by
  obtain ⟨p,pa,pr⟩ := a
  obtain ⟨q,qb,qr⟩ := b
  have eq : p=q := gh_chart_leftmost_unique Z hw ord pair pa qb
  subst q
  exact pr.1.1.1.eq_of_pairMember_iff Z.1 qr.1.1.1 (fun i k => (pr.2 i k).trans (qr.2 i k).symm)

set_option maxHeartbeats 2650000 in
theorem gh_ms_actual_weave_bad
    {w R I e E P Q T δ Q' K' T' J₀ digit Gate C n D U V F o o' z g h L H A B σ u v t x b y : M.Domain}
    (real : Baire_d J w R) (idx : Fseq_space_d J w w I) (nw : M.mem n w)
    (enum : M.IsSetBijectionFromTo J e I w)
    (data : GhMSActualRoutes Z w R I e n D U V F o o' z g h L H A B)
    (weave : GhMSWeave (M:=M) w A B u v t)
    (px : GhMSPlayAt Z w R n σ u x) (pb : GhMSPlayAt Z w R n σ v b) (py : GhMSPlayAt Z w R n σ t y)
    (good : ∀ c, M.mem c C ↔ M.mem c R ∧ GhMSGood (M:=M) w R e E c)
    (ord : M.IsOrdinal δ) (pair : M.IsCartesianProduct J Q w P)
    (pair' : M.IsCartesianProduct J Q' w δ) (space' : Fseq_space_d J w Q' K')
    (chart : GhMSLexChart Z w P Q δ J₀)
    (branch : ∀ σ x y f h r, Fn0_d w w σ → Fn0_d w w x → Fn0_d w w y → Fn0_d w P f →
      Fn0_d w Q h → Fn0_d w δ r → Td_zip_d x f h → Fseq_recode_d J J₀ h r →
      GhMSEval (M:=M) w e σ x y → (GhPlayBranch (M:=M) w δ Q' T' σ r ↔ GhPlayBranch (M:=M) w P Q T y f))
    (unpack : ∀ r, Fn0_d w δ r → ∃ x f h, Fn0_d w w x ∧ Fn0_d w P f ∧ Fn0_d w Q h ∧
      Td_zip_d x f h ∧ Fseq_recode_d J J₀ h r)
    (dual : ∀ c, Fn0_d w w c → (Tp_projection_d J w w Q' K' T' c ↔ ¬ GhMSGood (M:=M) w R e E c))
    (pf : Fn0_d δ w digit) (gate : GhMSDomainGate (M:=M) w δ I e digit Gate)
    (digits : ∀ a x, Rd_entry_d a x digit ↔
      ∃ b t, M.mem x w ∧ M.mem b P ∧ J.Codes t x b ∧ Rd_entry_d t a J₀)
    (bad : ¬ M.mem y C) :
    (¬ M.mem x C ∧ GhMSBadLE Z w δ Q' K' T' Gate n x y) ∨
    (¬ M.mem b C ∧ GhMSBadLE Z w δ Q' K' T' Gate n b y ∧ ¬ GhMSBadLE Z w δ Q' K' T' Gate n y b) := by
  let hw := real.1
  have realf {a} (ar : M.mem a R) : Fn0_d w w a := fn0_of_function_l K ((real.2 a).mp ar)
  have yf := realf py.1
  have ng : ¬ GhMSGood (M:=M) w R e E y := fun q => bad ((good y).mpr ⟨py.1,q⟩)
  obtain ⟨r,chosen,ry⟩ := gh_ms_choose_left_witness Z hw ord pair' space' ((dual y yf).mpr ng)
  obtain ⟨q,f,hf,qf,ff,hfun,zip,rec⟩ := unpack r ry.2.1
  obtain ⟨d,df,yd⟩ := gh_martin_eval_exists Z hw idx enum.1.1 yf qf
  have dr : M.mem d R := (real.2 d).mpr (fn0_function_l K df)
  have raw := (branch y q d f hf r yf qf df ff hfun ry.2.1 zip rec yd).mp ry
  obtain ⟨left,right⟩ := gh_ms_actual_weave_eval Z real nw idx enum data weave px pb py
  have one {s j tag p : M.Domain} (sr : M.mem s R)
      (fn : M.IsSetInjectionFromTo J j R R) (pq : Rd_entry_d p q j)
      (route : GhMartinTransport (M:=M) w D F tag p q)
      (embed : ∀ p q a c, Rd_entry_d p q j → M.mem a R → M.mem c R →
        GhMSEval (M:=M) w e s p a → GhMSEval (M:=M) w e y q c → a=c) :
      ¬ M.mem s C ∧ GhMSBadLE Z w δ Q' K' T' Gate n s y ∧
         ((∃ i, M.mem i tag) → ¬ GhMSBadLE Z w δ Q' K' T' Gate n y s) := by
    have sf := realf sr
    have pp := fn.1.input_mem_of_pairMember pq
    have pfun := realf pp
    obtain ⟨a,af,sa⟩ := gh_martin_eval_exists Z hw idx enum.1.1 sf pfun
    have ea : a=d := embed p q a d pq ((real.2 a).mpr (fn0_function_l K af)) dr sa yd
    obtain ⟨h₀,h₀f,zh⟩ := td_zip_exists_l Z pair pfun ff
    obtain ⟨r₀,r₀f,rec₀⟩ := ZF.fseq_compose_l J Z chart.1.1.1 (fn0_function_l K h₀f)
    have rr₀ := fn0_of_function_l K r₀f
    have scan := (branch s p d f h₀ r₀ sf pfun df ff h₀f rr₀ zh rec₀ (ea ▸ sa)).mpr raw
    have hit := gh_play_projects_real Z hw pair' space' scan
    have ns := (dual s sf).mp hit
    obtain ⟨r',chosen',rs⟩ := gh_ms_choose_left_witness Z hw ord pair' space' hit
    obtain ⟨u₀,v₀,c₀,cv,le,strict⟩ := gh_ms_route_packed_cuts Z real nw data chart pair pf gate digits
      pfun qf ff h₀f hfun rr₀ ry.2.1 zh zip rec₀ rec route
    obtain ⟨p',f',h',p'f,f'f,h'f,z',rc'⟩ := unpack r' rs.2.1
    have inp' := gh_ms_packed_input Z chart pair digits p'f f'f z' rc'
    obtain ⟨u',cu'⟩ := gh_ms_packed_cut_exists Z real nw data pf gate p'f rs.2.1 inp'
    obtain ⟨p₀,p₀f,p₀z⟩ := td_zip_exists_l Z pair' sf rr₀
    have pbr := (gh_martin_play_zip_iff Z hw pair' space' sf rr₀ p₀f p₀z).mp scan
    have first := gh_ms_leftmost_cut_le Z hw ord pair' chosen'
      ⟨fn0_function_l K p₀f,pbr,gh_path_left Z sf rr₀ p₀z⟩ (gh_path_right Z sf rr₀ p₀z) cu' c₀
    obtain ⟨_,_,fu,_,_,_⟩ := c₀
    have cvcopy := cv
    obtain ⟨_,_,fv,_,_,_⟩ := cvcopy
    refine ⟨fun sg => ns ((good s).mp sg).2,
      ⟨r',r,u',v₀,chosen',chosen,cu',cv,gh_martin_cut_trans Z hw ord fu fv first le⟩,?_⟩
    intro tagged arrow
    obtain ⟨r₁,r₂,v₁,u₁,choose₁,choose₂,cut₁,cut₂,back⟩ := arrow
    have eq1 : r₁=r := ms_same_left Z hw ord pair' choose₁ chosen
    have eq2 : r₂=r' := ms_same_left Z hw ord pair' choose₂ chosen'
    have v10 : v₁=v₀ := gh_martin_cut_unique Z hw (fn0_function_l K ry.2.1).1 (eq1 ▸ cut₁) cv
    have u10 : u₁=u' := gh_martin_cut_unique Z hw (fn0_function_l K rs.2.1).1 (eq2 ▸ cut₂) cu'
    have back' : GhMSCutLex (M:=M) w v₀ u' := v10 ▸ u10 ▸ back
    obtain ⟨_,_,fu',_,_,_⟩ := cu'
    exact gh_ms_cut_strict_no_reverse Z hw ord fu fv (strict tagged)
      (gh_martin_cut_trans Z hw ord fu' fu back' first)
  obtain ⟨p,_,pq|pq⟩ := data.real_cover q ((real.2 q).mpr (fn0_function_l K qf))
  · obtain ⟨ns,le,_⟩ := one px.1 data.left pq (data.left_route p q pq) left
    exact .inl ⟨ns,le⟩
  · obtain ⟨ns,le,strict⟩ := one pb.1 data.right pq (data.right_route p q pq) right
    exact .inr ⟨ns,le,strict data.right_strict⟩

#print axioms gh_ms_choose_left_witness
#print axioms gh_ms_actual_weave_bad
end UltimateL.Intro.RankMarker
