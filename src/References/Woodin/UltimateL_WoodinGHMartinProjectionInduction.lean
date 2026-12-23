import UltimateL_WoodinGHMartinProjectionBoundary
import UltimateL_WoodinGHMartinCommonPayoffRank

/-! Finite backwards induction for Claim 3, inside the model. The
source norm is fixed as one descends the word tree. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e k l D D' Q H π σ φ τ δ V n u s d : M.Domain}

private set_predicate Profile / profile_m (w R e n s σ V δ A) in M using Z,J :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(A,R,δ) ∧
    ∀ x a, rd_entry0_sat_l(x,a,A) ↔ x ∈ R ∧ GhMSValue(w,R,n,s,e,σ,V,x,a)⟫

private set_predicate ReverseBad / reverseBad_m (w R e δ V τ φ n u) in M using Z,J,Z.1 :=
  ⟪∃ s ∈ R, u ⊆ s ∧ ∃ A, ∃ B, Profile(w,R,e,n,s,τ,V,δ,A) ∧
    Profile(w,R,e,n,s,φ,V,δ,B) ∧ ¬ GhMSCompare(w,R,A,B)⟫

private theorem profile_of_local {α A : M.Domain}
    (af : M.IsSetFunctionFromTo J A R δ)
    (ar : ∀ x a, M.mem x R → (Rd_entry_d x a A ↔ GhMSValue Z w R n s e α V x a)) :
    Profile Z w R e n s α V δ A := by
  refine ⟨af,fun x a => ⟨fun p => ⟨af.input_mem_of_pairMember p,(ar _ _ (af.input_mem_of_pairMember p)).mp p⟩,
    fun p => (ar _ _ p.1).mpr p.2⟩⟩

private theorem local_of_profile {α A : M.Domain} (p : Profile Z w R e n s α V δ A)
    {x a} (xr : M.mem x R) : Rd_entry_d x a A ↔ GhMSValue Z w R n s e α V x a :=
  (p.2 x a).trans (and_iff_right xr)

include Z in
private theorem child_stamp {m i y : M.Domain} (mn : M.SuccessorOf m n) (nw : M.mem n w)
    (hw : M.IsOmega w) (uf : Fn0_d n w u) (us : M.MemberSubset u s)
    (yf : Fn0_d w w y) (same : GhAgree (M:=M) n s y) (yi : Rd_entry_d n i y) :
    ∃ v, GhMSChild (M:=M) w n m u i v ∧ M.MemberSubset v y := by
  obtain ⟨m',h,mw'⟩ := hw.1.2 n nw
  have mw := h.eq Z.1 mn ▸ mw'
  have ys := fn0_function_l K yf
  obtain ⟨v,vf,cut,_⟩ := ds_prefix_l J Z hw ys mw
  have uy : M.MemberSubset u y := by
    intro p pu
    obtain ⟨j,jn,b,_,jb⟩ := uf.1 p pu
    obtain ⟨p',jb',py⟩ := (same j jn b).mp ⟨p,jb,us p pu⟩
    exact J.unique jb' jb ▸ py
  exact ⟨v,⟨fn0_of_function_l K vf,ds_prefix_mono_l J (fn0_function_l K uf) vf.1
    ((ds_restrict_iff_l J (fn0_function_l K uf) ys.1).mpr uy) cut (fun i hi => (mn i).mpr (.inl hi)),
    (cut.2 _ _).mpr ⟨mn.predecessor_mem,yi⟩⟩,(ds_restrict_iff_l J vf ys.1).mp cut⟩

private theorem child_payoff_exists {m z α A i : M.Domain} (real : Baire_d J w R)
    (zero : ∀ a, ¬M.mem a z) (nw : M.mem n w) (mn : M.SuccessorOf m n) (sf : Fn0_d w w s)
    (p : Profile Z w R e n s α V δ A) (iw : M.mem i w) :
    ∃ C, GhMSActualChildPayoff Z w R e n m s V δ α i C := by
  obtain ⟨U,sec⟩ := gh_ms_norm_sections Z real zero p.1
  obtain ⟨C,iC⟩ := sec.rows i iw
  exact ⟨C,(gh_ms_actual_child_sections Z real zero nw mn sf (fun _ _ xr => local_of_profile Z p xr) sec iw iC).1⟩

set_option maxHeartbeats 3200000 in
/-- At any old stem the later splice does not increase the payoff relative
to the old reply, even when read with the norm of any earlier level.
The induction uses the internal finite maximum of the lengths of actual
counterexample words, not external standardness of the code or of k. -/
theorem gh_martin_reverse_old_profile {z E P W J₀ Y N G L B U X K₀ η F g h A C : M.Domain}
    (real : Baire_d J w R) (fs : Fseq_space_d J w w I) (enum : M.IsSetBijectionFromTo J e I w)
    (dc : Dc_d J w) (zero : ∀ a, ¬M.mem a z)
    (data : GhMSNestedMap Z w R I e k l D D' Q H π) (kw : M.mem k w) (kl : M.MemberSubset k l)
    (source : GhMSOriginalSource Z w E P W δ J₀ Y N G L)
    (chart : GhMSCommonPayoffChart Z w R e B N δ U X K₀) (σB : M.mem σ B) (φB : M.mem φ B)
    (sf : Fn0_d w w σ) (pf : Fn0_d w w φ)
    (ord : M.IsOrdinal η) (rank : M.IsSetFunctionFromTo J F X η)
    (rule : ∀ p q a b, Rd_entry_d p a F → Rd_entry_d q b F → (GhMSCompare Z w R p q ↔ a=b ∨ M.mem a b))
    (gf : Fn0_d w η g) (hf : Fn0_d w η h)
    (one : ∀ i a, Rd_entry_d i a g → GhMSCommonCoordinate Z w R I e N X F σ i a)
    (two : ∀ i a, Rd_entry_d i a h → GhMSCommonCoordinate Z w R I e N X F φ i a)
    (win : GhMSVectorLE (M:=M) k g h)
    (embed : ∀ p q a b, Rd_entry_d p q π → M.mem a R → M.mem b R →
      GhMSEval (M:=M) w e φ p a → GhMSEval (M:=M) w e τ q b → a=b)
    (copy : ∀ q a b, M.mem q R → (¬∃ p, Rd_entry_d p q π) → M.mem a R → M.mem b R →
      GhMSEval (M:=M) w e σ q a → GhMSEval (M:=M) w e τ q b → a=b)
    (dv : Rd_entry_d d V N) (dn : M.MemberSubset d n) (ud : M.mem u D) (uf : Fn0_d n w u)
    (sr : M.mem s R) (us : M.MemberSubset u s)
    (af : M.IsSetFunctionFromTo J A R δ) (cf : M.IsSetFunctionFromTo J C R δ)
    (ar : ∀ x a, Rd_entry_d x a A ↔ M.mem x R ∧ GhMSValue Z w R n s e τ V x a)
    (cr : ∀ x a, Rd_entry_d x a C ↔ M.mem x R ∧ GhMSValue Z w R n s e φ V x a) :
    GhMSCompare Z w R A C := by
  classical
  have hw := real.1
  have dw := source.table.input_mem_of_pairMember dv
  have vf := ((source.space V).mp (source.table.output_mem_of_pairMember dv)).1
  apply Classical.byContradiction
  intro no
  obtainₛ S,rs := ⟪v ∈ D | ∃ a ∈ w, d ⊆ a ∧ Fn0_d(a,w,v) ∧ ReverseBad(w,R,e,δ,V,τ,φ,a,v)⟫
  have fin := ZF.finite_subset_l J Z data.oldFinite (fun v vs => ((rs v).mp vs).1)
  obtainₛ T,rt,f,ff,fg := ⟪v ∈ S ↦ a | a ∈ w ∧ Fn0_d(a,w,v)⟫ using J
  case total => exact fun v vs => data.oldWords v ((rs v).mp vs).1
  case unique => exact fun _ _ _ _ a b => a.2.domain_eq_l Z.1 b.2
  have ft := ZF.finite_image_l J Z hw fin ff (fun a at' => by
    obtain ⟨v,vs,p⟩ := (rt a).mp at'
    exact ⟨v,vs,(fg v a).mpr ⟨vs,p⟩⟩)
  have tw : M.MemberSubset T w := fun a h => ((rt a).mp h).elim fun _ hv => hv.2.1
  obtain ⟨o,ow,uo⟩ := data.oldWords _ ud
  have nw : M.mem n w := uo.domain_eq_l Z.1 uf ▸ ow
  have us' : M.mem u S := (rs u).mpr ⟨ud,n,nw,dn,uf,s,sr,us,A,C,⟨af,ar⟩,⟨cf,cr⟩,no⟩
  obtain ⟨a,at',maximal⟩ := ZF.finite_max_l J Z hw (hw.isOrdinal K) ft tw ⟨n,(rt n).mpr ⟨u,us',nw,uf⟩⟩
  obtain ⟨v,vs,aw,vf₀⟩ := (rt a).mp at'
  obtain ⟨vd,a',_,da',vf',p⟩ := (rs v).mp vs
  have ea : a'=a := vf'.domain_eq_l Z.1 vf₀
  subst a'
  obtain ⟨t,tr,vt,A',C',pa,pc,bad⟩ := p
  have tf := fn0_of_function_l K ((real.2 t).mp tr)
  obtain ⟨m,ma,mw⟩ := hw.1.2 a aw
  have dm : M.MemberSubset d m := fun j jd => (ma j).mpr (.inl (da' j jd))
  apply bad
  apply (gh_ms_star_compare_first_moves_actual Z real dc zero aw ma tf pa.1 pc.1
    (fun _ _ xr => local_of_profile Z pa xr) (fun _ _ xr => local_of_profile Z pc xr)).mpr
  intro i iw
  obtain ⟨A₁,childA⟩ := child_payoff_exists Z real zero aw ma tf pa iw
  obtain ⟨t',t'f,agree,ai,a₁f,a₁r⟩ := childA
  have fullA : GhMSActualChildPayoff Z w R e a m t V δ τ i A₁ := ⟨t',t'f,agree,ai,a₁f,a₁r⟩
  obtain ⟨v',child,v't⟩ := child_stamp Z ma aw hw vf₀ vt t'f agree ai
  by_cases old : M.mem v' D
  · have tr' := (real.2 t').mpr (fn0_function_l K t'f)
    obtain ⟨C₁,c₁x,c₁r⟩ := chart.actual d m t' φ V dw mw tr' φB dv
    have c₁f := chart.values C₁ c₁x
    have p₁ : Profile Z w R e m t' φ V δ C₁ := ⟨c₁f,c₁r⟩
    refine ⟨i,iw,A₁,C₁,fullA,⟨t',t'f,agree,ai,c₁f,fun _ _ xr => local_of_profile Z p₁ xr⟩,?_⟩
    apply Classical.byContradiction
    intro hno
    have vs' : M.mem v' S := (rs v').mpr ⟨old,m,mw,dm,child.1,t',tr',v't,A₁,C₁,
      profile_of_local Z a₁f a₁r,p₁,hno⟩
    have bound := maximal m ((rt m).mpr ⟨v',vs',mw,child.1⟩)
    rcases bound with hlt|heq
    · exact KP.mem_irrefl_d K a (((hw.isOrdinal K).mem aw).transitive m hlt a ma.predecessor_mem)
    · exact KP.mem_irrefl_d K a (heq ▸ ma.predecessor_mem)
  by_cases fresh : M.mem v' D'
  · obtain ⟨S₀,s₀x,s₀r⟩ := chart.actual d a t σ V dw aw tr σB dv
    obtain ⟨V',_,av⟩ := source.table.2.2 a aw
    obtain ⟨_,x,xk,vx⟩ := (data.old v).mp vd
    have cmp := gh_martin_old_word_subcomparison Z real fs enum source da' dv av sf pf vx xk kw
      vf₀ tr vt ord rank chart.values rule gf hf one two win s₀r pc.2
    obtain ⟨j,jw,B₁,C₁,b₁,c₁,le⟩ := (gh_ms_star_compare_first_moves_actual Z real dc zero aw ma tf
      (chart.values S₀ s₀x) pc.1 (fun x y xr => (s₀r x y).trans (and_iff_right xr))
      (fun _ _ xr => local_of_profile Z pc xr)).mp cmp i iw
    have eq := gh_martin_fresh_child_payoff Z real data mw ma vf₀ vt child fresh old fullA b₁ copy vf
    exact ⟨j,jw,A₁,C₁,fullA,c₁,eq.symm ▸ le⟩
  · obtain ⟨j,jw,eq⟩ := gh_martin_outgoing_child_payoff (δ:=δ) Z real data aw mw ma kl vf₀ vt vd child fresh embed vf
    obtain ⟨C₁,c₁⟩ := child_payoff_exists Z real zero aw ma tf pc jw
    obtain rfl := eq _ _ fullA c₁
    exact ⟨j,jw,A₁,A₁,fullA,c₁,gh_ms_compare_reflexive Z a₁f⟩

#print axioms gh_martin_reverse_old_profile
end UltimateL.Intro.RankMarker
