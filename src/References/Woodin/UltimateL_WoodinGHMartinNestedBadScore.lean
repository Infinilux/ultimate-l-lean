import UltimateL_WoodinGHMartinNestedBadCut
import UltimateL_WoodinGHMartinWeaveBad

/-! Claim 3, the bad reply. Off the actual embedding image the new
reply's least witness already belongs to the opponent. In the image
we pull that exact witness back through the older reply, use the
actual winning old payoff, and lift the packed comparison to the new
cut. The packed ordinal path is never replaced along the embedding. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal LargeCardinal
open UltimateL.Intro.WeakCollapse UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem ms_le_candidate_plays {w δ Q H T G n σ a b u v : M.Domain}
    (hw : M.IsOmega w) (ord : M.IsOrdinal δ)
    (pair : M.IsCartesianProduct J Q w δ) (space : Fseq_space_d J w Q H)
    (choose : GhMSLeftWitness Z w δ Q H T σ a)
    (candidate : GhPlayBranch (M:=M) w δ Q T σ b)
    (uc : GhMSCut (M:=M) w δ G n a u) (vc : GhMSCut (M:=M) w δ G n b v) :
    GhMSCutLex (M:=M) w u v := by
  obtain ⟨p,pf,zip⟩ := td_zip_exists_l Z pair candidate.1 candidate.2.1
  have br := (gh_martin_play_zip_iff Z hw pair space candidate.1 candidate.2.1 pf zip).mp candidate
  exact gh_ms_leftmost_cut_le Z hw ord pair choose
    ⟨fn0_function_l K pf,br,gh_path_left Z candidate.1 candidate.2.1 zip⟩
    (gh_path_right Z candidate.1 candidate.2.1 zip) uc vc

set_option maxHeartbeats 2600000 in
theorem gh_ms_nested_bad_score
    {w R I e E C k l D D' Q₀ F π P Q T δ Q' H T' J₀ digit G η Y X σ φ τ : M.Domain}
    (real : Baire_d J w R) (idx : Fseq_space_d J w w I) (enum : M.IsSetBijectionFromTo J e I w)
    (kw : M.mem k w) (lw : M.mem l w) (kl : M.MemberSubset k l)
    (map : GhMSNestedMap Z w R I e k l D D' Q₀ F π)
    (good : ∀ c, M.mem c C ↔ M.mem c R ∧ GhMSGood (M:=M) w R e E c)
    (ord : M.IsOrdinal δ) (pair : M.IsCartesianProduct J Q w P)
    (pair' : M.IsCartesianProduct J Q' w δ) (space : Fseq_space_d J w Q' H)
    (chart : GhMSLexChart Z w P Q δ J₀)
    (branch : ∀ c x y f h r, Fn0_d w w c → Fn0_d w w x → Fn0_d w w y → Fn0_d w P f →
      Fn0_d w Q h → Fn0_d w δ r → Td_zip_d x f h → Fseq_recode_d J J₀ h r →
      GhMSEval (M:=M) w e c x y → (GhPlayBranch (M:=M) w δ Q' T' c r ↔ GhPlayBranch (M:=M) w P Q T y f))
    (unpack : ∀ r, Fn0_d w δ r → ∃ x f h, Fn0_d w w x ∧ Fn0_d w P f ∧ Fn0_d w Q h ∧
      Td_zip_d x f h ∧ Fseq_recode_d J J₀ h r)
    (dual : ∀ c, Fn0_d w w c → (Tp_projection_d J w w Q' H T' c ↔ ¬ GhMSGood (M:=M) w R e E c))
    (pf : Fn0_d δ w digit) (gate : GhMSDomainGate (M:=M) w δ I e digit G)
    (digits : ∀ a x, Rd_entry_d a x digit ↔
      ∃ b t, M.mem x w ∧ M.mem b P ∧ J.Codes t x b ∧ Rd_entry_d t a J₀)
    (sr : M.mem σ R) (pr : M.mem φ R) (tr : M.mem τ R)
    (inside : ∀ p q a c, Rd_entry_d p q π → M.mem a R → M.mem c R →
      GhMSEval (M:=M) w e φ p a → GhMSEval (M:=M) w e τ q c → a=c)
    (outside : ∀ q a c, M.mem q R → (¬ ∃ p, Rd_entry_d p q π) → M.mem a R → M.mem c R →
      GhMSEval (M:=M) w e σ q a → GhMSEval (M:=M) w e τ q c → a=c)
    (old : GhMSScore Z w C δ Q' H T' G η Y k X σ φ) (bad : ¬ M.mem τ C) :
    ¬ M.mem σ C ∧ GhMSBadLE Z w δ Q' H T' G l σ τ := by
  let hw := real.1
  have realf {d} (dr : M.mem d R) : Fn0_d w w d := fn0_of_function_l K ((real.2 d).mp dr)
  have real_mem {d} (df : Fn0_d w w d) : M.mem d R := (real.2 d).mpr (fn0_function_l K df)
  have tf := realf tr
  have sf := realf sr
  have pφ := realf pr
  have neg_of_branch {c r} (play : GhPlayBranch (M:=M) w δ Q' T' c r) : ¬ M.mem c C :=
    fun cb => (dual c play.1).mp (gh_play_projects_real Z hw pair' space play) ((good c).mp cb).2
  have cut_new {q r : M.Domain} (qf : Fn0_d w w q) (rf : Fn0_d w δ r)
      (inp : GhMSInputWord (M:=M) digit r q) : ∃ v, GhMSCut (M:=M) w δ G l r v := by
    obtain ⟨j,t,s,c,a,ex⟩ := gh_martin_first_exit Z hw map.newFinite map.newWords map.newRoot qf
    obtain ⟨v,_,_,vc⟩ := gh_ms_cut_from_numbered_exit Z real lw map.new map.newClosed pf gate qf rf inp ex
    exact ⟨v,vc⟩
  have badτ : ¬ GhMSGood (M:=M) w R e E τ := fun p => bad ((good τ).mpr ⟨tr,p⟩)
  obtain ⟨rτ,chosen,τplay⟩ := gh_ms_choose_left_witness Z hw ord pair' space ((dual τ tf).mpr badτ)
  obtain ⟨q,f,h,qf,ff,hf,zip,rec⟩ := unpack rτ τplay.2.1
  obtain ⟨a,af,τa⟩ := gh_martin_eval_exists Z hw idx enum.1.1 tf qf
  have raw := (branch τ q a f h rτ tf qf af ff hf τplay.2.1 zip rec τa).mp τplay
  by_cases image : ∃ p, Rd_entry_d p q π
  · obtain ⟨p,pq⟩ := image
    have pf' := realf (map.inj.1.input_mem_of_pairMember pq)
    obtain ⟨b,bf,φb⟩ := gh_martin_eval_exists Z hw idx enum.1.1 pφ pf'
    have eq : b=a := inside p q b a pq (real_mem bf) (real_mem af) φb τa
    obtain ⟨h₀,h₀f,zip₀⟩ := td_zip_exists_l Z pair pf' ff
    obtain ⟨r₀,r₀f,rec₀⟩ := ZF.fseq_compose_l J Z chart.1.1.1 (fn0_function_l K h₀f)
    have rr₀ := fn0_of_function_l K r₀f
    have cand := (branch φ p a f h₀ r₀ pφ pf' af ff h₀f rr₀ zip₀ rec₀ (eq ▸ φb)).mpr raw
    have nφ := neg_of_branch cand
    have score := (old.resolve_left (fun a => nφ a.2)).resolve_right (fun a => nφ a.2.1)
    obtain ⟨nσ,_,rσ,rφ,u,v,leftσ,leftφ,oldσ,oldφ,oldle⟩ := score
    obtain ⟨u₀,v₀,u₀c,v₀c,through⟩ := gh_ms_nested_packed_cuts Z real kw lw map chart pair pf gate digits
      pf' qf ff h₀f hf rr₀ τplay.2.1 zip₀ zip rec₀ rec pq
    have mid := ms_le_candidate_plays Z hw ord pair' space leftφ cand oldφ u₀c
    have cutf {x z j} (c : GhMSCut (M:=M) w δ G j x z) : ∃ n, Fn0_d n δ z := by
      obtain ⟨n,_,f,_,_,_⟩ := c
      exact ⟨n,f⟩
    obtain ⟨_,vf⟩ := cutf oldφ
    obtain ⟨_,uf⟩ := cutf u₀c
    obtain ⟨_,vf₀⟩ := cutf v₀c
    have le := gh_martin_cut_trans Z hw ord uf vf₀
      (gh_martin_cut_trans Z hw ord vf uf oldle mid) through
    obtain ⟨p',f',h',p'f,f'f,h'f,z',rc'⟩ := unpack rσ (by obtain ⟨_,_,r⟩ := leftσ; exact fn0_of_function_l K r.1)
    have inp' := gh_ms_packed_input Z chart pair digits p'f f'f z' rc'
    have rsf : Fn0_d w δ rσ := by obtain ⟨_,_,r⟩ := leftσ; exact fn0_of_function_l K r.1
    obtain ⟨u',uc',ext⟩ := gh_ms_nested_source_cut Z real kw lw kl map pf gate p'f rsf inp' oldσ
    exact ⟨nσ,rσ,rτ,u',v₀,leftσ,chosen,uc',v₀c,gh_ms_lift_left_cut Z hw rsf oldσ uc' v₀c ext le⟩
  · obtain ⟨b,bf,σb⟩ := gh_martin_eval_exists Z hw idx enum.1.1 sf qf
    have eq : b=a := outside q b a (real_mem qf) image (real_mem bf) (real_mem af) σb τa
    have cand := (branch σ q a f h rτ sf qf af ff hf τplay.2.1 zip rec (eq ▸ σb)).mpr raw
    have nσ := neg_of_branch cand
    obtain ⟨v,vc⟩ := cut_new qf τplay.2.1 (gh_ms_packed_input Z chart pair digits qf ff zip rec)
    obtain ⟨rσ,leftσ,σplay⟩ := gh_ms_choose_left_witness Z hw ord pair' space (gh_play_projects_real Z hw pair' space cand)
    obtain ⟨p',f',h',p'f,f'f,h'f,z',rc'⟩ := unpack rσ σplay.2.1
    obtain ⟨u,uc⟩ := cut_new p'f σplay.2.1 (gh_ms_packed_input Z chart pair digits p'f f'f z' rc')
    exact ⟨nσ,rσ,rτ,u,v,leftσ,chosen,uc,vc,ms_le_candidate_plays Z hw ord pair' space leftσ cand uc vc⟩

#print axioms gh_ms_nested_bad_score
end UltimateL.Intro.RankMarker
