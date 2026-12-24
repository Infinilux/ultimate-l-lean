import RouteAAuthenticTapes
/- Source restriction of cff81c52 project declarations, all original bodies. -/
namespace UltimateL.RouteAOriginal.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
noncomputable def decode : Formula 1 2 :=
  od_eval_m (𝒞 := kpair_convention_l) (.bound 1) .newest

theorem decode_closed : decode.FreeClosed := od_eval_m_freeClosed _ _ rfl rfl

universe u
noncomputable def gh_raw_od_m (φ : Formula 1 2) : Formula 1 1 :=
  .existsE (.conj ((KP.ord0_m (.newest : Term 1)).bind (fun _ => .newest))
    (.forallE (.iff (φ.bind (fun i => .bound i.castSucc))
      (Formula.extensionalEq .newest (.bound 2)))))

theorem gh_raw_od_closed (φ : Formula 1 2) (cl : φ.FreeClosed) :
    (gh_raw_od_m φ).FreeClosed :=
  ⟨(Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _ => rfl) _).mpr (KP.ord0_m_freeClosed _ rfl),
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _ => rfl) _).mpr cl,
    Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))⟩

theorem gh_raw_od_model_truth (L : Structure.{u}) (x : L.Domain)
    (φ : Formula 1 2) (cl : φ.FreeClosed) :
    Formula.satisfies (⟨fun _ => x,fun _ => x⟩ : Env L 1) (gh_raw_od_m φ) ↔
      ∃ q : L.Domain,
        Formula.satisfies (⟨fun _ => q,fun _ => q⟩ : Env L 1) (KP.ord0_m .newest) ∧
        ∀ y : L.Domain, Formula.satisfies (⟨Fin.cases y (fun _ => q),fun _ => q⟩ : Env L 2) φ ↔
          L.SameMembers y x := by
  let ρ : Env L 1 := ⟨fun _ => x,fun _ => x⟩
  have oq (q : L.Domain) :
      Formula.satisfies (ρ.push q) ((KP.ord0_m (.newest : Term 1)).bind (fun _ => .newest)) ↔
      Formula.satisfies (⟨fun _ => q,fun _ => q⟩ : Env L 1) (KP.ord0_m .newest) := by
    let τ : Env L 1 := ⟨fun _ => q,fun _ => q⟩
    have eq : (Definitional.Env.substitute (ρ.push q) (fun _ : Fin 1 => .newest)).bound = τ.bound := rfl
    exact (Formula.satisfies_bind (ρ.push q) (fun _ => .newest) (KP.ord0_m (.newest : Term 1))).trans
      (Formula.closed_env_l _ (KP.ord0_m_freeClosed _ rfl) eq)
  simp only [gh_raw_od_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_extensionalEq_iff]
  refine exists_congr fun q => and_congr (oq q) (forall_congr' fun y => ?_)
  let v : Env L 2 := ⟨Fin.cases y (fun _ => q),fun _ => q⟩
  have eq : (Definitional.Env.substitute ((ρ.push q).push y) (fun i : Fin 2 => .bound i.castSucc)).bound = v.bound :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have read := (Formula.satisfies_bind ((ρ.push q).push y) (fun i => .bound i.castSucc) φ).trans
    (Formula.closed_env_l φ cl eq)
  exact iff_congr read Iff.rfl

def GhNativeRootDecoder (T x : M.Domain) (φ : Formula 1 2) : Prop :=
  ∃ hx : M.mem x T,
    let N := rt_model_l T ⟨⟨x,hx⟩⟩
    let r : N.Domain := ⟨x,hx⟩
    Formula.satisfies (⟨fun _ => r,fun _ => r⟩ : Env N 1) (gh_raw_od_m φ)

def GhOriginalDecodeCertificate (T x : M.Domain) : Prop :=
  ∃ hx : M.mem x T,
    let N := rt_model_l T ⟨⟨x,hx⟩⟩
    let r : N.Domain := ⟨x,hx⟩
    ∃ q : N.Domain,
      Formula.satisfies (⟨fun _ => q,fun _ => q⟩ : Env N 1) (KP.ord0_m .newest) ∧
      Formula.satisfies (⟨Fin.cases r (fun _ => q),fun _ => q⟩ : Env N 2) decode ∧
      ∀ y : N.Domain, y ≠ r →
        ¬ Formula.satisfies (⟨Fin.cases y (fun _ => q),fun _ => q⟩ : Env N 2) decode

include Z in
theorem gh_original_root_certificate_iff {T x : M.Domain} (tr : M.TransitiveSet T) :
    GhNativeRootDecoder (M := M) T x decode ↔ GhOriginalDecodeCertificate (M := M) T x := by
  constructor
  · rintro ⟨hx,dec⟩
    let N := rt_model_l T ⟨⟨x,hx⟩⟩
    let r : N.Domain := ⟨x,hx⟩
    have ext := rt_model_ext_l Z.1 tr (show Nonempty {y // M.mem y T} from ⟨r⟩)
    obtain ⟨q,ord,law⟩ := (gh_raw_od_model_truth N r decode decode_closed).mp dec
    refine ⟨hx,q,ord,(law r).mpr (fun _ => Iff.rfl),?_⟩
    intro y neq yes
    exact neq (ext.eq_of_same_members y r ((law y).mp yes))
  · rintro ⟨hx,q,ord,yes,unique⟩
    let N := rt_model_l T ⟨⟨x,hx⟩⟩
    let r : N.Domain := ⟨x,hx⟩
    have ext := rt_model_ext_l Z.1 tr (show Nonempty {y // M.mem y T} from ⟨r⟩)
    refine ⟨hx,(gh_raw_od_model_truth N r decode decode_closed).mpr ⟨q,ord,?_⟩⟩
    intro y
    constructor
    · intro hy
      obtain rfl : y = r := Classical.byContradiction (fun n => unique y n hy)
      exact fun _ => Iff.rfl
    · intro hs
      obtain rfl := ext.eq_of_same_members y r hs
      exact yes
variable {T : M.Domain} (tr : M.TransitiveSet T)
  (nt : Nonempty {x // M.mem x T}) (rud : Rd_closed_d T)
local_alias "N" => rt_model_l T nt
local_alias "P" => gh_rud_pair Z rud
local_alias "I" => rt_pair_l tr nt Z.1 P

set_option maxHeartbeats 2400000 in
theorem gh_native_od_code_unique (w α z p x y : (N).Domain) (ow : M.IsOmega w.val)
    (hx : Od_code_d I α z p x) (hy : Od_code_d I α z p y) : x = y := by
  obtain ⟨v,X,e,a,s,ov,rx,ee,_,sa,cs,lx⟩ := hx
  obtain ⟨u,Y,d,b,r,ou,ry,ed,_,sb,cr,ly⟩ := hy
  have ext := rt_model_ext_l Z.1 tr nt
  have omega := rt_omega_l tr nt Z.1 w ow
  have ev := ov.eq_l ext omega
  have eu := ou.eq_l ext omega
  subst v
  subst u
  have hx := gh_native_v_to_rank Z tr nt rud α X rx
  have hy := gh_native_v_to_rank Z tr nt rud α Y ry
  have same : X = Y := Subtype.ext (hx.unique_l Z tr X.property Y.property hy)
  subst Y
  have eqe := ext.eq_of_same_members e d (fun i => iff_of_false (ee i) (ed i))
  subst d
  have eqa : a = b := Subtype.ext (sc_num_injective_l J Z ow
    (gh_rud_sc_num_up Z tr nt rud w a z sa) (gh_rud_sc_num_up Z tr nt rud w b z sb))
  subst b
  have eqs : s = r := Subtype.ext (oc_seq_injective_l J Z ow
    (gh_rud_oc_seq_up Z tr nt rud w s p cs) (gh_rud_oc_seq_up Z tr nt rud w r p cr))
  subst r
  exact ly.2 x lx.1

theorem gh_native_od_eval_unique (w q x y : (N).Domain) (ow : M.IsOmega w.val)
    (hx : Od_eval_d I q x) (hy : Od_eval_d I q y) : x = y := by
  obtain ⟨α,z,p,t,pa,pq,hx⟩ := hx
  obtain ⟨β,b,r,s,pb,pr,hy⟩ := hy
  have pair := gh_rud_oc_pair_up Z tr nt rud
  obtain ⟨et,ep⟩ := oc_pair_injective_l J Z (pair t p q pq) (pair s r q pr)
  have eqt : t = s := Subtype.ext et
  have eqp : p = r := Subtype.ext ep
  subst s
  subst r
  obtain ⟨ea,ez⟩ := oc_pair_injective_l J Z (pair α z t pa) (pair β b t pb)
  have eqa : α = β := Subtype.ext ea
  have eqz : z = b := Subtype.ext ez
  subst β
  subst b
  exact gh_native_od_code_unique Z tr nt rud w α z p x y ow hx hy

theorem gh_native_od_eval_is_ord (q x : (N).Domain) (h : Od_eval_d I q x) :
    Formula.satisfies (⟨fun _ => q,fun _ => q⟩ : Env (N) 1) (KP.ord0_m .newest) := by
  obtain ⟨_,_,p,t,_,pq,_⟩ := h
  have oq := (oc_pair_types_l J Z (gh_rud_oc_pair_up Z tr nt rud t p q pq)).2.2
  let ρ : Env (N) 1 := ⟨fun _ => q,fun _ => q⟩
  let η : Env M 1 := image_env_l (M := rt_model_l T nt) (fun z => z.val) ρ
  exact (rt_model_delta_l tr nt (KP.ord0_delta_l .newest) ρ).mpr
    ((KP.ord0_sat_l K η .newest).mpr oq)

set_option maxHeartbeats 1800000 in
theorem gh_native_decode_read (q x : (N).Domain) :
    Formula.satisfies (⟨Fin.cases x (fun _ => q),fun _ => q⟩ : Env (N) 2) decode ↔
      Od_eval_d I q x :=
  by rw [decode,od_eval_sat_l I (rt_model_ext_l Z.1 tr nt)]; rfl

include Z tr rud in
theorem gh_native_root_iff_positive {w x : M.Domain} (ow : M.IsOmega w) (wt : M.mem w T)
    (xt : M.mem x T) :
    GhNativeRootDecoder (M := M) T x decode ↔
    let Y := rt_model_l T ⟨⟨x,xt⟩⟩
    let r : Y.Domain := ⟨x,xt⟩
    ∃ q : Y.Domain, Formula.satisfies (⟨Fin.cases r (fun _ => q),fun _ => q⟩ : Env Y 2) decode := by
  rw [gh_original_root_certificate_iff Z tr]
  constructor
  · rintro ⟨_,q,_,yes,_⟩
    exact ⟨q,yes⟩
  rintro ⟨q,yes⟩
  let n : Nonempty {y // M.mem y T} := ⟨⟨x,xt⟩⟩
  let X : (rt_model_l T n).Domain := ⟨x,xt⟩
  have hit := (gh_native_decode_read Z tr n rud q X).mp yes
  refine ⟨xt,q,gh_native_od_eval_is_ord Z tr n rud q X hit,yes,?_⟩
  intro y ne hy
  exact ne (gh_native_od_eval_unique Z tr n rud ⟨w,wt⟩ q y X ow
    ((gh_native_decode_read Z tr n rud q y).mp hy) hit)

include Z tr rud in
theorem gh_native_root_iff_fields {w x : M.Domain} (ow : M.IsOmega w) (wt : M.mem w T)
    (xt : M.mem x T) :
    GhNativeRootDecoder (M := M) T x decode ↔
    let n : Nonempty {y // M.mem y T} := ⟨⟨x,xt⟩⟩
    let Y := rt_model_l T n
    let J' := rt_pair_l tr n Z.1 P
    let v : Y.Domain := ⟨w,wt⟩
    let r : Y.Domain := ⟨x,xt⟩
    ∃ q α z p t X e a s : Y.Domain,
      Oc_pair_d J' α z t ∧ Oc_pair_d J' t p q ∧ Vr_d T α.val X.val ∧
      (∀ i, ¬ Y.mem i e) ∧ Y.mem e X ∧ Sc_num_d J' v a z ∧ Oc_seq_d J' v s p ∧
      Od_local_d J' v X e a s r := by
  rw [gh_native_root_iff_positive Z tr rud ow wt xt]
  let n : Nonempty {y // M.mem y T} := ⟨⟨x,xt⟩⟩
  let Y := rt_model_l T n
  let v : Y.Domain := ⟨w,wt⟩
  let r : Y.Domain := ⟨x,xt⟩
  have ov := rt_omega_l tr n Z.1 v ow
  constructor
  · rintro ⟨q,yes⟩
    obtain ⟨α,z,p,t,pair,pair',u,X,e,a,s,ou,rank,he,ex,sc,os,local'⟩ :=
      (gh_native_decode_read Z tr n rud q r).mp yes
    have eq := ou.eq_l (rt_model_ext_l Z.1 tr n) ov
    subst u
    exact ⟨q,α,z,p,t,X,e,a,s,pair,pair',gh_native_v_to_rank Z tr n rud α X rank,he,ex,sc,os,local'⟩
  rintro ⟨q,α,z,p,t,X,e,a,s,pair,pair',rank,he,ex,sc,os,local'⟩
  exact ⟨q,(gh_native_decode_read Z tr n rud q r).mpr
    ⟨α,z,p,t,pair,pair',v,X,e,a,s,ov,gh_rank_to_native_v Z tr n rud α X rank,he,ex,sc,os,local'⟩⟩
end UltimateL.RouteAOriginal.RankMarker
