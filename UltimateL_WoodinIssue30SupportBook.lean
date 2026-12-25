import UltimateL_WoodinIssue30WideLayer
/-!
# Steel 6.6: every genuine countable support is available in one captured hull

The two tables are collected before the application of 6.7. Thus each
γ in X ∩ Λ carries both V_γ and its object-countable power, in X itself.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {B D L J b t : M.Domain}

set_predicate CountPart / countPart_m (w W D) in M using I :=
  ⟪∀ z, z ∈ D ↔ z ⊆ W ∧ Formula.satisfies_cardinalLessOrEqual_iff(z,w)⟫

set_predicate PowerAt / powerAt_m (w γ D) in M using C,I,Z.1 :=
  ⟪∃ W, v_sat_l(γ,W) ∧ CountPart(w,W,D)⟫

theorem tables (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ) (rank : V_d I Λ V) :
    ∃ A T U G, M.IsSetFunctionFromTo I T Λ A ∧ M.IsSetFunctionFromTo I G Λ U ∧
      ∀ γ W D, M.PairMember I γ W T → M.PairMember I γ D G →
        V_d I γ W ∧ CountPart C w W D := by
  let φ : BinarySchema 0 := ⟨closedₛ v_m kpair_convention_l (.bound 1) .newest⟩
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => w⟩
  have rd γ W : φ.denote ρ γ W ↔ V_d I γ W := by
    simp only [φ,schema_eval,v_sat_l I Z.1];rfl
  obtain ⟨A,T,fn,h⟩ := ZFC.collect_choice_l I C φ ρ Λ (by
    intro γ gl
    obtain ⟨W,v⟩ := ZF.v_exists_l I Z (lim.1.mem gl)
    exact ⟨W,(rd γ W).mpr v⟩)
  let ψ : BinarySchema 1 := ⟨closedₛ powerAt_m (.bound 2) (.bound 1) .newest⟩
  let τ : Env M 1 := ⟨fun _ => w,fun _ => w⟩
  have read γ D : ψ.denote τ γ D ↔ PowerAt C w γ D := by
    simp only [ψ,schema_eval,powerAt_sat_l C];rfl
  obtain ⟨U,G,fg,g⟩ := ZFC.collect_choice_l I C ψ τ Λ (by
    intro γ gl
    obtain ⟨W,v⟩ := ZF.v_exists_l I Z (lim.1.mem gl)
    obtain ⟨D,_,p⟩ := ct_countable_power_l I C hw lim rank (ZF.v_mem_l I Z v rank gl)
    exact ⟨D,(read γ D).mpr ⟨W,v,p⟩⟩)
  refine ⟨A,T,U,G,fn,fg,?_⟩
  intro γ W D hw hd
  have rw' := (rd γ W).mp (h γ W hw)
  obtain ⟨W',vr,cp⟩ := (read γ D).mp (g γ D hd)
  obtain rfl := ZF.v_unique_l I Z vr rw'
  exact ⟨rw',cp⟩

variable {C}

theorem count_part (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ)
    (rank : V_d I Λ V) (wv : M.mem W V) (part : CountPart C w W D) :
    Ct_cond_d I w V D := by
  obtain ⟨D',cond,parts⟩ := ct_countable_power_l I C hw lim rank wv
  exact (Z.1.eq_of_same_members D' D (fun z => (parts z).trans (part z).symm)) ▸ cond

theorem point_in (count : M.CardinalLessOrEqual I X w) (part : CountPart C w W D)
    (trace : Sp_inter_d W X t) : M.mem t D := by
  have sub : M.MemberSubset t X := fun z hz => ((trace z).mp hz).1
  obtainₛ g, hg := ⟪t ↪ X⟫ using I via sub
  obtain ⟨f,hf⟩ := count
  exact (part t).mpr ⟨fun z hz => ((trace z).mp hz).2,ZF.exists_compositionInjection Z I hg hf⟩


structure Prepared (C : M.Models ZFC) (w Λ V θ H b χ L B X : M.Domain) : Prop where
  omega : M.IsOmega w
  limit : M.IsLimitOrdinal Λ
  above : M.mem w Λ
  rank : V_d I Λ V
  layer : Layer C w V θ H
  base : Base C w χ L B
  source : M.mem H B
  trace : Sp_inter_d H B X
  point : Point C w Λ b H X
  lambdaX : M.mem Λ X
  vX : M.mem V X
  skolem : ∃ c R u E S T A G, Smem_d I c H R ∧ Ssk_d I w c H u E S T A G ∧
    M.mem T B ∧ M.mem G B
  supports : ∀ γ, M.mem γ Λ → M.mem γ X →
    ∃ W D, V_d I γ W ∧ CountPart C w W D ∧ M.mem W X ∧ M.mem D X

theorem prepare (C : M.Models ZFC) (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ)
    (wl : M.mem w Λ) (rank : V_d I Λ V) (cond : Ct_cond_d I w V b)
    (a : Layer C w V θ H) {S} (small : M.CardinalLessOrEqual I S w) :
    ∃ χ L B X, Prepared C w Λ V θ H b χ L B X ∧ M.MemberSubset S B := by
  obtain ⟨A,T,U,G,ft,fg,info⟩ := tables C hw lim rank
  have tr := v_transitive_l I a.rank
  have vd := tr V a.vh
  obtain ⟨c,R,m,rel⟩ := smdl_membership_l I Z (X:=H) ⟨V,a.vh⟩
  obtain ⟨u,E,J,K,D,F,sk⟩ := ssk_exists_l I C hw c m.2.1
  let ps : Fin 4 → M.Domain := fun i => [T,G,K,F].get i
  obtain ⟨P,fin,pm⟩ := ZF.finite_params_l I Z hw ps
  obtainₛ Q, join := ⟪S ∪ P⟫
  have cq := ZF.countable_union_two_l I Z hw small (ZF.finite_countable_l I Z hw fin) join
  obtain ⟨χ,L,B,X,base,qb,hb,lb,vb,trace,point⟩ := capture_trace C hw rank cond vd cq
  have par i := qb _ ((join _).mpr (.inr ((pm (ps i)).mpr ⟨i,rfl⟩)))
  have lh := v_subset_mem_l I a.rank a.vh (ZF.v_ordinal_subset_l I Z rank)
  refine ⟨χ,L,B,X,⟨hw,lim,wl,rank,a,base,hb,trace,point,(trace Λ).mpr ⟨lb,lh⟩,
    (trace V).mpr ⟨vb,a.vh⟩,⟨c,R,u,E,J,K,D,F,⟨m,rel⟩,sk,par 2,par 3⟩,?_⟩,
    fun s h => qb s ((join s).mpr (.inl h))⟩
  intro γ gl gx
  have gb := ((trace γ).mp gx).1
  obtain ⟨W,_,hw'⟩ := ft.2.2 γ gl
  obtain ⟨D,_,hd'⟩ := fg.2.2 γ gl
  obtain ⟨r,p⟩ := info γ W D hw' hd'
  have wv := ZF.v_mem_l I Z r rank gl
  have dv := (count_part hw lim rank wv p).1.1
  exact ⟨W,D,r,p,(trace W).mpr ⟨base.evaluate hw (par 0) gb ft hw',vd W wv⟩,
    (trace D).mpr ⟨base.evaluate hw (par 1) gb fg hd',vd D dv⟩⟩

#print axioms prepare
#print axioms point_in
end UltimateL.Intro.WeakCollapse.Steel66
