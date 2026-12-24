import UBScaleRowBridge

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u

section Formulas
variable {M N : Structure.{u}} (Z : M.Models ZF) (W : N.Models ZF)
variable (h : M.Domain → N.Domain) (el : ModelElementary h)

private set_predicate PrefixLaw / prefixLaw_m (X Y t) in M :=
  ⟪∀ a b, rd_entry0_sat_l(a,b,t) ↔ a ∈ Y ∧ b ∈ X ∧ b ⊆ a⟫

include Z W el in
theorem elementary_prefix_law {X Y t : M.Domain} (law : PrefixLaw X Y t) :
    PrefixLaw (h X) (h Y) (h t) := by
  let ρ : Env M 3 := ⟨fun i => [X,Y,t].get i,fun _ => X⟩
  let φ := prefixLaw_m (.bound (0:Fin 3)) (.bound 1) (.bound 2)
  have cl : φ.FreeClosed := by apply prefixLaw_m_freeClosed <;> rfl
  exact (prefixLaw_sat_l W.1 (image_env_l h ρ) ..).mp
    ((el φ cl ρ).mp ((prefixLaw_sat_l Z.1 ρ ..).mpr law))

include Z in
theorem label_bound_at {Pool Codes charts U c D G α q a : M.Domain}
    (fn : Fn0_d Pool Codes charts) (uc : Rd_entry_d U c charts)
    (quad : Rd_quad_d c D G α q) :
    Rq_label_bound_d charts U a ↔ M.mem a α := by
  refine ⟨?_,fun aa => ⟨c,D,G,α,q,uc,quad,aa⟩⟩
  rintro ⟨c',D',G',α',q',uc',quad',aa⟩
  obtain rfl := (fn0_function_l (ZF.modelsKP Z) fn).1.2 U c c' uc uc'
  exact (quad'.unique_l quad).2.2.1 ▸ aa
end Formulas

section Tower
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P R b : M.Domain} {J : M.Domain → Prop}
    (hw : M.IsOmega w) (woodin : Woodin_d I δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I w V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P R P J)
local_alias "N" => ft_structure_l Z order gen
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order gen)
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)
local_alias "O" => ct_order_l Z carrier order
local_alias "E" => extension_l M Z P R P J
local_alias "ZE" => preserves_zf_l O Z gen
local_alias "IE" => kp_pair_l (ZF.modelsKP ZE)

variable (e : CheckedMap M E) (ground : ∀ a, Gval_d M P R P J a (e.map a))
    (π : CheckedMap N E)
    (copies : ∀ p, Ct_copy_d C order gen e.map p (π.map p))
    (h : M.Domain → N.Domain) (images : ∀ a, Ft_image_d Z order gen a (h a))
    (el : ModelElementary h)
    (hb : J b) (ec : ∀ a t, Check_d M b a t → Qval_d M P R P J t (e.map a))

variable {κ μ k θ Λ alphabet Q T Pool enum charts Codes : M.Domain}
    (δκ : M.mem δ κ) (oκ : M.IsOrdinal κ)
    (inside : M.mem μ κ) (small : M.IsSetInjectionFromTo I k P μ)
    (fixθ : π.map (h θ)=e.map θ)
    (cht : Rq_pool_quotients_d Z w alphabet θ Pool Codes charts)
    (high : ∀ U, M.mem U Pool → ∀ D, FilterZF.Maximal_d (ℳ:=M) D U → Ed_complete_d κ D U)

include C hw woodin rank carrier order gen e ground π copies h images el hb ec δκ oκ inside small fixθ cht high in
theorem actual_tower_rows :
    MSRowComparisons e π h (w:=w) (Λ:=Λ) (P:=alphabet) (Q:=Q) (T:=T)
      (Pool:=Pool) (enum:=enum) (θ:=θ) (charts:=charts) := by
  have tfn := elementary_fn Z ZN h el cht.function
  refine ⟨?_,?_⟩
  · intro len x i U a a' _ _ ready same
    obtain ⟨s,n,_,_,_,_,_,sf,nu,cand⟩ := ready
    have up := (sf.bound_l nu).2
    obtain ⟨c,D,G,α,q,uc,cd,_,u,ch⟩ := cht.at_l Z up cand nu
      (fn0_function_l (ZF.modelsKP Z) sf).1.2
    obtain ⟨U',G',q',jg,row⟩ := tower_row_bridge C hw woodin rank carrier order gen e ground π copies h images el
      hb ec δκ oκ inside small fixθ u (high U up D u) ch
    have eq := row.rank_identity C
    have bound : M.mem a α ↔ N.mem a' (h α) :=
      ⟨fun aa => π.mem.mp (same ▸ eq ▸ e.mem.mpr aa),
        fun aa => e.mem.mp (same.symm ▸ eq.symm ▸ π.mem.mpr aa)⟩
    exact (label_bound_at Z cht.function uc cd).trans
      (bound.trans (label_bound_at ZN tfn (elementary_rd Z ZN h el uc) (elementary_quad Z ZN h el cd)).symm)
  · intro len x i j U W a b a' b' _ _ _ edge ea eb
    obtain ⟨s,s',n,m,r,r',succ,sub⟩ := edge
    obtain ⟨_,_,_,_,_,sf,nu,cand⟩ := r
    obtain ⟨_,_,_,_,_,sf',mw,cand'⟩ := r'
    have up := (sf.bound_l nu).2
    have wp := (sf'.bound_l mw).2
    obtain ⟨c,D,G,α,q,uc,cd,words,u,ch⟩ := cht.at_l Z up cand nu
      (fn0_function_l (ZF.modelsKP Z) sf).1.2
    obtain ⟨d,L,H,β,l,wd,dd,words',v,ch'⟩ := cht.at_l Z wp cand' mw
      (fn0_function_l (ZF.modelsKP Z) sf').1.2
    have nu' : Rd_entry_d n U s' := nu.elim fun p hp => ⟨p,hp.1,sub p hp.2⟩
    have nm : M.MemberSubset n m := fun x nx => (succ x).mpr (.inl nx)
    obtain ⟨t,tf,law⟩ := rq_prefix_map_l Z nm ((rq_words_l Z).mp words) ((rq_words_l Z).mp words')
    have push := (rq_project_iff_push_l Z ((rq_words_l Z).mp words)
      ((rq_words_l Z).mp words') u.1 law).mp (cand'.2 n m U W nu' mw nm)
    have step := tower_paired_steps C hw woodin rank carrier order gen e ground π copies h images el
      hb ec δκ oκ inside small fixθ u v (high U up D u) (high W wp L v) ch ch' tf push ea eb
    exact (rq_label_step_at_l Z cht.function uc wd cd dd tf law).trans
      (step.trans (rq_label_step_at_l ZN tfn (elementary_rd Z ZN h el uc) (elementary_rd Z ZN h el wd)
        (elementary_quad Z ZN h el cd) (elementary_quad Z ZN h el dd)
        (elementary_fn Z ZN h el tf) (elementary_prefix_law Z ZN h el law)).symm)

include C hw woodin rank carrier order gen e ground π copies h images el hb ec δκ oκ inside small fixθ cht high in
theorem actual_tower_weak_ms_tree_equal {A F S : M.Domain} {B G S' : N.Domain}
    (hv : N.IsOmega (h w)) (hE : E.IsOmega (e.map w))
    (fixw : e.map w=π.map (h w)) (fixΛ : e.map Λ=π.map (h Λ))
    (naturals : ∀ n, M.mem n w → e.map n=π.map (h n))
    (ei : N.IsSetInjective IN (h enum))
    (prod : M.IsCartesianProduct I A w Λ) (prod' : N.IsCartesianProduct IN B (h w) (h Λ))
    (fs : Fseq_space_d I w A F) (gs : Fseq_space_d IN (h w) B G)
    (nodes : ∀ p, M.mem p S ↔ M.mem p F ∧ Rq_complement_node_d w alphabet Q T Pool enum θ charts Λ p)
    (nodes' : ∀ p', N.mem p' S' ↔ N.mem p' G ∧
      Rq_complement_node_d (h w) (h alphabet) (h Q) (h T) (h Pool) (h enum) (h θ) (h charts) (h Λ) p') :
    e.map S=π.map S' :=
  actual_weak_ms_tree_equal Z ZN ZE e π h el hw hv hE fixw fixΛ naturals ei
    (actual_tower_rows C hw woodin rank carrier order gen e ground π copies h images el hb ec
      δκ oκ inside small fixθ cht high) prod prod' fs gs nodes nodes'

#print axioms elementary_prefix_law
#print axioms label_bound_at
#print axioms actual_tower_rows
#print axioms actual_tower_weak_ms_tree_equal
end Tower
end UltimateL.HODSeat.UBScaleSource

