import UltimateL_WoodinCodedCut

/-! Transfer a unique definition on an actual Jensen level. The
definability of that level in the relative model is a separate issue. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- The two inputs to φ are the candidate real and one ordinal.
The unused slot z is reserved for the OD code of the level. -/
def DefinedOn (Y x : M.Domain) : Prop :=
  M.mem x Y ∧ ∃ q, M.IsOrdinal q ∧ M.mem q Y ∧ ∃ φ : Formula 1 2, φ.FreeClosed ∧
    ∀ y, M.mem y Y → ∀ z,
      (Formula.satisfies (((⟨fun i => [q,z].get i,fun _ => q⟩ : Env M 2).push y).push Y)
        (lr_rel_m φ .newest (fun i => .bound i.succ.castSucc)) ↔ y = x)

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem definedOn_pull (W : N.Models ZF) (e : FullMap N M) {Y x : N.Domain}
    (h : DefinedOn (M := M) (e.map Y) (e.map x)) : DefinedOn (M := N) Y x := by
  obtain ⟨hx,q,oq,hq,φ,cl,law⟩ := h
  obtain ⟨a,ha,rfl⟩ := (e.full Y q).mp hq
  have oa := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full).mpr oq
  refine ⟨e.mem.mp hx,a,oa,ha,φ,cl,?_⟩
  intro y hy z
  let ρ := ((⟨fun i => [a,z].get i,fun _ => a⟩ : Env N 2).push y).push Y
  let η := ((⟨fun i => [e.map a,e.map z].get i,fun _ => e.map a⟩ : Env M 2).push
    (e.map y)).push (e.map Y)
  have eq : image_env_l e.map ρ = η := by
    unfold η
    rw [image_env_l,Env.push,Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i => i.elim0))))),rfl⟩
  have t := delta0_image_l e.map e.inj e.full
    (lr_rel_delta_l φ (.newest : Term 4) (fun i => .bound i.succ.castSucc)) ρ
  rw [eq] at t
  exact t.trans ((law (e.map y) (e.mem.mpr hy) (e.map z)).trans
    ⟨fun he => e.inj he,congrArg e.map⟩)

noncomputable def levelSchema (φ : Formula 1 2) (cl : φ.FreeClosed) : UnarySchema 2 :=
  ⟨closedₛ[show Definitional.Formula.FreeClosed
    (Definitional.Formula.existsE (.conj (od_eval_m (𝒞 := kpair_convention_l) (.bound 3) .newest)
      (.conj (.mem (.bound 1) .newest)
        (lr_rel_m φ .newest (fun i => .bound i.succ.castSucc)))) : Formula 1 3) from
      ⟨od_eval_m_freeClosed _ _ rfl rfl,⟨rfl,rfl⟩,
        lr_rel_closed_l _ cl _ _ rfl (fun _ => rfl)⟩]
    .existsE (.conj (od_eval_m (𝒞 := kpair_convention_l) (.bound 3) .newest)
      (.conj (.mem (.bound 1) .newest)
        (lr_rel_m φ .newest (fun i => .bound i.succ.castSucc))))⟩

include Z in
/-- Eliminate the level as a parameter by substituting its ordinal
code. The seed is never passed as an extra parameter to the definition. -/
theorem od_of_level {Y x : M.Domain} (od : Od_d (M := M) Y)
    (h : DefinedOn (M := M) Y x) : Od_d (M := M) x := by
  obtain ⟨hx,q,oq,_,φ,cl,law⟩ := h
  obtain ⟨p,ev⟩ := (od_code_range_l I Z).mp od
  let ρ : Env M 2 := ⟨fun i => [q,p].get i,fun _ => q⟩
  refine od_of_unique_l Z (levelSchema φ cl) ρ
    (Fin.cases oq (Fin.cases (od_eval_ordinal_l I Z ev) (fun i => i.elim0))) ?_
  intro y
  simp only [schema_read,levelSchema,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,od_eval_sat_l I Z.1]
  constructor
  · rintro ⟨B,hB,hy,read⟩
    obtain rfl := od_eval_unique_l I Z hB ev
    exact (law _ hy p).mp read
  · rintro rfl
    exact ⟨Y,ev,hx,(law _ hx p).mpr rfl⟩

variable (d : RankCut Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)
local_alias "tr" => v_transitive_l I d.rank

include k in
theorem level_down {T x : K.Domain} {β Y : M.Domain}
    (low : M.mem β d.α) (level : Ja_d (M := M) T.val β Y)
    (defn : DefinedOn (M := M) Y x.val) :
    ∃ b y : K.Domain, b.val = β ∧ y.val = Y ∧ Ja_d (M := K) T b y ∧
      DefinedOn (M := K) y x := by
  let e : FullMap K M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,rank_inclusion tr d.ne⟩
  let b : K.Domain := ⟨β,ZF.v_ordinal_mem_l I Z d.rank low⟩
  have ob : K.IsOrdinal b :=
    (KP.kp_ord_image_l (ZF.modelsKP k) (ZF.modelsKP Z) e.map e.inj e.full).mpr level.1
  obtain ⟨y,hy⟩ := ja_value_exists_l T (ZF.models_kpi_l k) b
  have up := ja_value_image_l e.map e.inj e.full hy
  have eq : e.map y = Y := ja_value_unique_l T.val (ZF.models_kpi_l Z) up level.2
  refine ⟨b,y,rfl,eq,⟨ob,hy⟩,definedOn_pull Z k e ?_⟩
  rw [eq]
  exact defn

#print axioms od_of_level
#print axioms level_down
end UltimateL.Intro.RankMarker
