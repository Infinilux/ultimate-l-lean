import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.Model.SetTheory.LevyReflection
import YesMetaZFC.SetTheory.CumulativeRegularCover
import YesMetaZFC.SetTheory.Card.Cofinality.RegularLength
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-!
# Finite Lévy reflection at an arbitrarily prescribed regular cofinality

Choose, by internal transfinite dependent choice, a sequence of
cardinal heights. Each reflects all requested witness queries on every
preceding layer. Its supremum has cofinality exactly the length of
the sequence. No external countability, ω-standardness, well-foundedness,
or larger inaccessible is required.
-/
namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate WideRow / wideRowCode[𝒞] (A H x W X) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(x) ∧ V_d(x,X) ∧ A ∈ X ∧
    ∃ γ ∈ x, V_d(γ,W) ∧
      ∀ i b, Formula.satisfies_orderedPairMem_iff(i,b,H) → b ∈ γ⟫

noncomputable def wideStep (Φ : Lr_family) : BinarySchema 1 :=
  { code := closedₛ .existsE (.existsE (.conj
      (wideRowCode 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
      (lr_step_m Φ (.bound 1) .newest))) }

theorem wideStep_sat (Z : M.Models ZF) (Φ : Lr_family) (ρ : Env M 1) (s y : M.Domain) :
    (wideStep (𝒞 := 𝒞) Φ).denote ρ s y ↔
      ∃ W X, WideRow I (ρ.bound 0) s y W X ∧ Lr_step_d Φ W X := by
  simp only [wideStep, schema_eval, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, wideRowCode_sat_l I Z.1, lr_step_sat_l]
  rfl

theorem wide_chain (C : M.Models ZFC) {ω δ}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I δ)
    (Φ : Lr_family) (A : M.Domain) :
    ∃ θ, M.IsCardinal I θ ∧ M.IsLimitOrdinal θ ∧ M.IsCofinality I δ θ ∧
    ∀ α, M.mem α θ → ∃ γ β W X, M.mem α γ ∧ M.mem γ β ∧ M.mem β θ ∧
      V_d I γ W ∧ V_d I β X ∧ M.mem A X ∧ Lr_step_d Φ W X := by
  let Z := ZFC.models_zf_l C
  let φ := wideStep (𝒞 := 𝒞) Φ
  let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  have row {F i j x} (seq : M.IsRecursiveSequence I (φ.denote ρ) F i)
      (jx : M.PairMember I j x F) :
      ∃ R, M.IsRestrictionOf I R F j ∧ ∃ W X, WideRow I A R x W X ∧ Lr_step_d Φ W X :=
    (seq.2 j ((seq.1.2.2 j).mpr ⟨x, jx⟩) x jx).imp fun R r =>
      ⟨r.1, (wideStep_sat I Z Φ ρ R x).mp r.2⟩
  have card {F i j x} (seq : M.IsRecursiveSequence I (φ.denote ρ) F i)
      (jx : M.PairMember I j x F) : M.IsCardinal I x := by
    obtain ⟨_,_,_,_,s,_⟩ := row seq jx
    exact s.1
  obtain ⟨F,seq⟩ := ZFC.transfinite_dependent_choice_l I C hw reg.isCardinal.1 φ ρ (by
    intro i H _ hist
    obtainₛ S, sr := ⟪ranₛ(H)⟫ via hist.1.2
    obtain ⟨γ,W,gr,_,vw,sw⟩ := ZFC.v_regular_cover_l I C hw S
    obtain ⟨Y,step⟩ := ZF.lr_step_exists_l I Z hw Φ W
    obtainₛ B, hb := ⟪{A,Y}⟫
    obtainₛ T, ht := ⟪{γ,B}⟫
    obtain ⟨β,X,br,_,vx,tx⟩ := ZFC.v_regular_cover_l I C hw T
    have tr := v_transitive_l I vx
    have gx := tr _ tx _ ((ht γ).mpr (.inl rfl))
    have bx := tr _ tx _ ((ht B).mpr (.inr rfl))
    have ax := tr _ bx _ ((hb A).mpr (.inl rfl))
    have yx := tr _ bx _ ((hb Y).mpr (.inr rfl))
    refine ⟨β,(wideStep_sat I Z Φ ρ H β).mpr
      ⟨W,X,⟨br.isCardinal,vx,ax,γ,ZF.v_ordinal_height_l Z vx gr.isCardinal.1 gx,vw,?_⟩,
        step.mono_l (fun _ h => h) (tr _ yx)⟩⟩
    intro j b jb
    exact ZF.v_ordinal_height_l Z vw (card hist jb).1
      (v_transitive_l I vw S sw b ((sr b).mpr ⟨j,jb⟩)))
  obtainₛ S, sr := ⟪ranₛ(F)⟫ via seq.1.2
  obtainₛ θ, un := ⟪⋃S⟫
  have ord := Structure.IsOrdinal.of_union (ZF.modelsKP Z) un
    (fun b bs => ((sr b).mp bs).elim fun _ jb => (card seq jb).1)
  have inc {i j x y} (ij : M.mem i j) (ix : M.PairMember I i x F)
      (jy : M.PairMember I j y F) : M.mem x y := by
    obtain ⟨_,res,_,_,⟨hy,_,_,γ,gy,_,prev⟩,_⟩ := row seq jy
    exact hy.1.transitive _ gy _ (prev i x ((res.2 i x).mpr ⟨ij,ix⟩))
  have below {i x} (ix : M.PairMember I i x F) : M.mem x θ := by
    obtain ⟨j,jd,ij⟩ := reg.isLimitOrdinal.2.2 i ((seq.1.2.2 i).mpr ⟨x,ix⟩)
    obtain ⟨y,jy⟩ := (seq.1.2.2 j).mp jd
    exact (un x).mpr ⟨y,(sr y).mpr ⟨j,jy⟩,inc ij ix jy⟩
  have lim : M.IsLimitOrdinal θ := by
    obtain ⟨i,id⟩ := reg.isLimitOrdinal.2.1
    obtain ⟨x,ix⟩ := (seq.1.2.2 i).mp id
    refine ⟨ord,⟨x,below ix⟩,fun a at' => ?_⟩
    obtain ⟨b,bs,ab⟩ := (un a).mp at'
    obtain ⟨j,jb⟩ := (sr b).mp bs
    exact ⟨b,below jb,ab⟩
  have cofinal : M.IsCofinalOrdinalSequence I F δ θ :=
    ⟨lim,⟨⟨seq.1,fun _ _ _ ia => (card seq ia).1⟩,fun _ _ _ _ ij _ _ ia jb => inc ij ia jb⟩,
      ⟨ord,⟨seq.1,fun _ _ _ ia => (card seq ia).1⟩,S,sr,un⟩,fun _ _ _ ix => below ix⟩
  refine ⟨θ,⟨ord,?_⟩,lim,cf_regular_length_l I C reg cofinal,?_⟩
  · intro a ha eq
    obtain ⟨b,bs,ab⟩ := (un a).mp ha
    obtain ⟨i,ib⟩ := (sr b).mp bs
    obtain ⟨_,ia⟩ := eq.symm Z I
    obtain ⟨_,bit⟩ := ZF.exists_inclusionInjection Z I (ord.transitive _ (below ib))
    exact ZF.cardinal_not_le_member_l I Z (card seq ib) ab
      (ZF.exists_compositionInjection Z I bit ia.1)
  · intro a ha
    obtain ⟨b,bs,ab⟩ := (un a).mp ha
    obtain ⟨i,ib⟩ := (sr b).mp bs
    obtain ⟨j,jd,ij⟩ := reg.isLimitOrdinal.2.2 i ((seq.1.2.2 i).mpr ⟨b,ib⟩)
    obtain ⟨β,jb⟩ := (seq.1.2.2 j).mp jd
    obtain ⟨_,res,W,X,⟨_,vx,ax,γ,gb,vw,prev⟩,step⟩ := row seq jb
    exact ⟨γ,β,W,X,(v_ordinal_l I vw).transitive _ (prev _ _ ((res.2 _ _).mpr ⟨ij,ib⟩)) _ ab,
      gb,below jb,vw,vx,ax,step⟩

theorem finite_rank_bound (Z : M.Models ZF) {θ T : M.Domain}
    (lim : M.IsLimitOrdinal θ) (vt : V_d I θ T)
    {n} (v : Fin n → M.Domain) (hv : ∀ i, M.mem (v i) T) :
    ∃ α B, M.mem α θ ∧ V_d I α B ∧ ∀ i, M.mem (v i) B := by
  induction n with
  | zero =>
    obtain ⟨α,ha⟩ := lim.2.1
    obtain ⟨B,vb⟩ := ZF.v_exists_l I Z (lim.1.mem ha)
    exact ⟨α,B,ha,vb,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨α,B,ha,vb,all⟩ := ih (fun i => v i.succ) (fun i => hv i.succ)
    obtain ⟨β,D,hb,vd,first⟩ := (ZF.v_limit_mem_l I Z vt lim.2.2 _).mp (hv 0)
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (lim.1.mem ha) (lim.1.mem hb) with eq|ab|ba
    · subst β
      have eq := ZF.v_unique_l I Z vd vb
      exact ⟨α,B,ha,vb,fun i => Fin.cases (eq ▸ first) all i⟩
    · have sub := v_transitive_l I vd _ (ZF.v_mem_l I Z vb vd ab)
      exact ⟨β,D,hb,vd,fun i => Fin.cases first (fun j => sub _ (all j)) i⟩
    · have sub := v_transitive_l I vb _ (ZF.v_mem_l I Z vd vb ba)
      exact ⟨α,B,ha,vb,fun i => Fin.cases (sub _ first) all i⟩

theorem levy_reflection_regular (C : M.Models ZFC) {δ}
    (reg : M.IsRegularCardinal I δ) (Φ : List Lr_formula) (A : M.Domain) :
    ∃ θ T, V_d I θ T ∧ M.IsCardinal I θ ∧ M.IsLimitOrdinal θ ∧
      M.IsCofinality I δ θ ∧ M.mem A T ∧ ∀ q ∈ Φ, Lr_reflect_d q.2.val T := by
  let Z := ZFC.models_zf_l C
  obtainₛ ω, hw := ⟪ωₛ[M]⟫
  let Ψ := Φ.flatMap (fun q : Lr_formula => @lr_queries_l q.1 q.2.val q.2.property)
  obtain ⟨θ,card,lim,cf,step⟩ := wide_chain I C hw reg Ψ A
  obtain ⟨T,vt⟩ := ZF.v_exists_l I Z lim.1
  have tr := v_transitive_l I vt
  obtain ⟨α,ha⟩ := lim.2.1
  obtain ⟨_,_,_,_,_,_,bt,_,vx,ax,_⟩ := step α ha
  have closed : Lr_step_d Ψ T T := by
    intro q hq ρ hρ hex
    obtain ⟨a,B,at',vb,hb⟩ := finite_rank_bound I Z lim vt ρ.bound hρ
    obtain ⟨γ,β,W,X,ag,_,bt,vw,vx,_,s⟩ := step a at'
    have bw := v_transitive_l I vw _ (ZF.v_mem_l I Z vb vw ag)
    obtain ⟨x,xx,ok⟩ := s q hq ρ (fun i => bw _ (hb i)) hex
    exact ⟨x,tr _ (ZF.v_mem_l I Z vx vt bt) _ xx,ok⟩
  refine ⟨θ,T,vt,card,lim,cf,tr _ (ZF.v_mem_l I Z vx vt bt) _ ax,fun q hq ρ hρ => ?_⟩
  exact lr_reflect_core_l q.2.val q.2.property
    (fun r hr => closed r (List.mem_flatMap.mpr ⟨q,hq,hr⟩))
    ρ (ρ.push T) .newest (fun i => .bound i.succ) rfl (fun _ => rfl) hρ

variable (C : M.Models ZFC)
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

theorem levy_reflection_window {δ}
    (reg : M.IsRegularCardinal J δ) (Φ : List Lr_formula) (A : M.Domain) :
    ∃ θ T, V_d J θ T ∧ M.IsCardinal J θ ∧
      (∃ ν, M.IsCofinality J ν θ ∧ M.MemberSubset δ ν) ∧
      M.mem A T ∧ ∀ q ∈ Φ, Lr_reflect_d q.2.val T := by
  obtain ⟨θ,T,vt,card,_,cf,h,ok⟩ := levy_reflection_regular J C reg Φ A
  exact ⟨θ,T,vt,card,⟨δ,cf,fun _ => id⟩,h,ok⟩

end UltimateL.CaptureModel
