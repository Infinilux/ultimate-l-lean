import UltimateL_WoodinGHSlidingLocalWitness

/-! Transport the *same* local verification on the retained small
Rud-closed enclosure. Every purported alternative positive in the
larger collapse is read in that same enclosure, using uniqueness of
the unchanged actual recursive evaluation table. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "K₁" => ZF.models_kpi_l Z
variable {S β U H T L D D' w X e a s x E w' X' e' a' s' x' E' : M.Domain}

include Z in
set_option maxHeartbeats 1700000 in
theorem gh_sliding_local_tape_collapse
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β U)
    (sU : M.mem S U) (sub : M.MemberSubset H U) (sH : M.mem S H)
    (cover : GhSlidingQueryCover S β U H ghSlidingFixedQueries)
    (iso : Mc_iso_d H T L) (tt : M.TransitiveSet T) (sT : M.mem S T)
    (td : M.TransitiveSet D) (rd : Rd_closed_d D) (dU : M.mem D U)
    (td' : M.TransitiveSet D') (rd' : Rd_closed_d D')
    (wd : M.mem w D) (Xd : M.mem X D) (ed : M.mem e D) (ad : M.mem a D) (sd : M.mem s D)
    (xd : M.mem x D) (Ed : M.mem E D)
    (dm : Rd_entry_d D D' L) (wm : Rd_entry_d w w' L) (Xm : Rd_entry_d X X' L)
    (em : Rd_entry_d e e' L) (am : Rd_entry_d a a' L) (sm : Rd_entry_d s s' L)
    (xm : Rd_entry_d x x' L) (Em : Rd_entry_d E E' L)
    (pos : GhFixedLocal Z D w X e a s x E)
    (unique : ∀ y, M.mem y U → GhFixedLocal Z U w X e a s y E → y = x)
    (assign : GhRelativeAssignments Z T w' X' E') :
    GhLocalTape Z T w' X' e' a' s' x' := by
  let hn : Nonempty {v // M.mem v H} := ⟨⟨S,sH⟩⟩
  let un : Nonempty {v // M.mem v U} := ⟨⟨S,sU⟩⟩
  let tn : Nonempty {v // M.mem v T} := ⟨⟨S,sT⟩⟩
  let HH := rt_model_l H hn
  let TT := rt_model_l T tn
  let inc := ghHullInc sub hn un
  have tu := ja_transitive_l S K₁ trS up.2
  have law y y' (ym : Rd_entry_d y y' L) (yd : M.mem y D) :
      GhFixedLocal Z D w X e a s y E ↔ GhFixedLocal Z D' w' X' e' a' s' y' E' := by
    let p (z : M.Domain) (h : M.mem z H) : HH.Domain := ⟨z,h⟩
    let q (z : M.Domain) (h : M.mem z T) : TT.Domain := ⟨z,h⟩
    let ρ : Env HH 8 := ⟨fun i => [p w (iso.function.bound_l wm).1,p X (iso.function.bound_l Xm).1,
      p e (iso.function.bound_l em).1,p a (iso.function.bound_l am).1,p s (iso.function.bound_l sm).1,
      p y (iso.function.bound_l ym).1,p E (iso.function.bound_l Em).1,p D (iso.function.bound_l dm).1].get i,
      fun _ => ⟨S,sH⟩⟩
    let η : Env TT 8 := ⟨fun i => [q w' (iso.function.bound_l wm).2,q X' (iso.function.bound_l Xm).2,
      q e' (iso.function.bound_l em).2,q a' (iso.function.bound_l am).2,q s' (iso.function.bound_l sm).2,
      q y' (iso.function.bound_l ym).2,q E' (iso.function.bound_l Em).2,q D' (iso.function.bound_l dm).2].get i,
      fun _ => ⟨S,sT⟩⟩
    have maps : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val L := by
      refine Fin.cases wm ?_
      refine Fin.cases Xm ?_
      refine Fin.cases em ?_
      refine Fin.cases am ?_
      refine Fin.cases sm ?_
      refine Fin.cases ym ?_
      refine Fin.cases Em ?_
      exact Fin.cases dm (fun i => i.elim0)
    let dn : Nonempty {v // M.mem v D} := ⟨⟨w,wd⟩⟩
    let dn' : Nonempty {v // M.mem v D'} := ⟨⟨w',(iso.member w D w' D' wm dm).mp wd⟩⟩
    let ρM : Env M 8 := ⟨fun i => [w,X,e,a,s,y,E,D].get i,fun _ => D⟩
    let ηM : Env M 8 := ⟨fun i => [w',X',e',a',s',y',E',D'].get i,fun _ => D'⟩
    let ri : Env (rt_model_l U un) 8 := image_env_l inc ρ
    have oldBind : (image_env_l (N := M) Subtype.val ri).bound = ρM.bound := by
      funext i
      refine Fin.cases rfl ?_ i
      intro i; refine Fin.cases rfl ?_ i
      intro i; refine Fin.cases rfl ?_ i
      intro i; refine Fin.cases rfl ?_ i
      intro i; refine Fin.cases rfl ?_ i
      intro i; refine Fin.cases rfl ?_ i
      intro i; refine Fin.cases rfl ?_ i
      intro i; exact Fin.cases rfl (fun i => i.elim0) i
    have newBind : (image_env_l (N := M) Subtype.val η).bound = ηM.bound := by
      funext i
      refine Fin.cases rfl ?_ i
      intro i; refine Fin.cases rfl ?_ i
      intro i; refine Fin.cases rfl ?_ i
      intro i; refine Fin.cases rfl ?_ i
      intro i; refine Fin.cases rfl ?_ i
      intro i; refine Fin.cases rfl ?_ i
      intro i; refine Fin.cases rfl ?_ i
      intro i; exact Fin.cases rfl (fun i => i.elim0) i
    have oldTruth : Formula.satisfies ρM ghSlidingFixedVerify ↔ GhFixedLocal Z D w X e a s y E :=
      gh_sliding_fixed_read_iff Z td dn rd ⟨w,wd⟩ ⟨X,Xd⟩ ⟨e,ed⟩ ⟨a,ad⟩ ⟨s,sd⟩ ⟨y,yd⟩ ⟨E,Ed⟩
    have newTruth : Formula.satisfies ηM ghSlidingFixedVerify ↔ GhFixedLocal Z D' w' X' e' a' s' y' E' :=
      gh_sliding_fixed_read_iff Z td' dn' rd'
          ⟨w',(iso.member w D w' D' wm dm).mp wd⟩
          ⟨X',(iso.member X D X' D' Xm dm).mp Xd⟩ ⟨e',(iso.member e D e' D' em dm).mp ed⟩
          ⟨a',(iso.member a D a' D' am dm).mp ad⟩ ⟨s',(iso.member s D s' D' sm dm).mp sd⟩
          ⟨y',(iso.member y D y' D' ym dm).mp yd⟩ ⟨E',(iso.member E D E' D' Em dm).mp Ed⟩
    have old : Formula.satisfies ri ghSlidingFixedVerify ↔ GhFixedLocal Z D w X e a s y E :=
      (rt_model_delta_l tu un gh_sliding_fixed_verify_delta ri).trans
        ((Formula.closed_env_l _ gh_sliding_fixed_verify_closed oldBind).trans oldTruth)
    have new : Formula.satisfies η ghSlidingFixedVerify ↔ GhFixedLocal Z D' w' X' e' a' s' y' E' :=
      (rt_model_delta_l tt tn gh_sliding_fixed_verify_delta η).trans
        ((Formula.closed_env_l _ gh_sliding_fixed_verify_closed newBind).trans newTruth)
    have reflect := gh_sliding_delta_agreement Z lim trS up sU sub sH ghSlidingFixedVerify
      gh_sliding_fixed_verify_closed gh_sliding_fixed_verify_delta cover ρ
    have collapse := iso.toMc_map_d.formula_l hn tn ghSlidingFixedVerify gh_sliding_fixed_verify_closed ρ η maps
    exact old.symm.trans (reflect.symm.trans (collapse.trans new))
  have pos' := (law x x' xm xd).mp pos
  refine ⟨E',assign,gh_fixed_local_mono Z (tt D' (iso.function.bound_l dm).2) pos',?_⟩
  intro y' yT no
  obtain ⟨y,yH,ym⟩ := (iso.bijection_l K).2 y' yT
  have yX' : M.mem y' X' := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := no
    exact h
  have yd := td X Xd y ((iso.member y X y' X' ym Xm).mpr yX')
  have small := gh_fixed_local_enclosed Z td' pos' no
  have big := gh_fixed_local_mono Z (tu D dU) ((law y y' ym yd).mpr small)
  have yx := unique y (sub _ yH) big
  exact (iso.bijection_l K).1.1.1.2 x y' x' (yx ▸ ym) xm

#print axioms gh_sliding_local_tape_collapse
end UltimateL.Intro.RankMarker
