import UltimateL_WoodinGHSlidingCodeTapes
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}

variable {α D' w' α' z' t' p' q' a' s' : M.Domain}

include Z in
set_option maxHeartbeats 2200000 in
/-- Transfer the whole original code tuple. The finite query asks only
for the bounded relativization to the retained transitive domain. The
ambient parameters of the image are exactly the actual collapse values.
In particular T need not satisfy ZF or supply new pair certificates. -/
theorem gh_sliding_codes_collapse
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β U)
    (sU : M.mem S U) (sub : M.MemberSubset H U) (sH : M.mem S H)
    (cover : GhSlidingQueryCover S β U H ghSlidingCodeQueries)
    (iso : Mc_iso_d H T L) (tt : M.TransitiveSet T) (sT : M.mem S T)
    (Dmap : Rd_entry_d D D' L)
    (wmap : Rd_entry_d w w' L)
    (αmap : Rd_entry_d α α' L)
    (zmap : Rd_entry_d z z' L)
    (tmap : Rd_entry_d t t' L)
    (pmap : Rd_entry_d p p' L)
    (qmap : Rd_entry_d q q' L)
    (amap : Rd_entry_d a a' L)
    (smap : Rd_entry_d s s' L)
    (td : M.TransitiveSet D) (rd : Rd_closed_d D)
    (td' : M.TransitiveSet D') (rd' : Rd_closed_d D')
    (wd : M.mem w D) (αd : M.mem α D) (zd : M.mem z D) (td0 : M.mem t D) (pd : M.mem p D) (qd : M.mem q D) (ad : M.mem a D) (sd : M.mem s D)
    (pt : GhPairCert J D α z t) (pq : GhPairCert J D t p q)
    (syn : GhSyntaxTape Z D w a z) (seq : GhSeqTape Z D w s p) :
    GhPairCert J T α' z' t' ∧ GhPairCert J T t' p' q' ∧
      GhSyntaxTape Z T w' a' z' ∧ GhSeqTape Z T w' s' p' := by
  let hn : Nonempty {y // M.mem y H} := ⟨⟨S,sH⟩⟩
  let un : Nonempty {y // M.mem y U} := ⟨⟨S,sU⟩⟩
  let tn : Nonempty {y // M.mem y T} := ⟨⟨S,sT⟩⟩
  let inc := ghHullInc sub hn un
  let ρ : Env (rt_model_l H hn) 9 :=
    ⟨fun i => [⟨w,(iso.function.bound_l wmap).1⟩,
      ⟨α,(iso.function.bound_l αmap).1⟩,
      ⟨z,(iso.function.bound_l zmap).1⟩,
      ⟨t,(iso.function.bound_l tmap).1⟩,
      ⟨p,(iso.function.bound_l pmap).1⟩,
      ⟨q,(iso.function.bound_l qmap).1⟩,
      ⟨a,(iso.function.bound_l amap).1⟩,
      ⟨s,(iso.function.bound_l smap).1⟩,
      ⟨D,(iso.function.bound_l Dmap).1⟩].get i,fun _ => ⟨S,sH⟩⟩
  let η : Env (rt_model_l T tn) 9 :=
    ⟨fun i => [⟨w',(iso.function.bound_l wmap).2⟩,
      ⟨α',(iso.function.bound_l αmap).2⟩,
      ⟨z',(iso.function.bound_l zmap).2⟩,
      ⟨t',(iso.function.bound_l tmap).2⟩,
      ⟨p',(iso.function.bound_l pmap).2⟩,
      ⟨q',(iso.function.bound_l qmap).2⟩,
      ⟨a',(iso.function.bound_l amap).2⟩,
      ⟨s',(iso.function.bound_l smap).2⟩,
      ⟨D',(iso.function.bound_l Dmap).2⟩].get i,fun _ => ⟨S,sT⟩⟩
  have map : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val L :=
    Fin.cases wmap (Fin.cases αmap (Fin.cases zmap (Fin.cases tmap (Fin.cases pmap (Fin.cases qmap (Fin.cases amap (Fin.cases smap (Fin.cases Dmap (fun i => i.elim0)))))))))
  let ρM := image_env_l Subtype.val (image_env_l inc ρ)
  let ηM := image_env_l Subtype.val η
  have tu := ja_transitive_l S P₀ trS up.2
  have toU := gh_sliding_delta_agreement Z lim trS up sU sub sH ghSlidingCodesVerify
    gh_sliding_codes_closed gh_sliding_codes_delta cover ρ
  have toT := iso.toMc_map_d.formula_l hn tn ghSlidingCodesVerify gh_sliding_codes_closed ρ η map
  have carry : Formula.satisfies ρM ghSlidingCodesVerify ↔ Formula.satisfies ηM ghSlidingCodesVerify :=
    (rt_model_delta_l tu un gh_sliding_codes_delta (image_env_l inc ρ)).symm.trans
      (toU.symm.trans (toT.trans (rt_model_delta_l tt tn gh_sliding_codes_delta η)))
  have readU := gh_sliding_codes_read Z td ⟨⟨w,wd⟩⟩ rd
      ⟨w,wd⟩ ⟨α,αd⟩ ⟨z,zd⟩ ⟨t,td0⟩ ⟨p,pd⟩ ⟨q,qd⟩ ⟨a,ad⟩ ⟨s,sd⟩ ρM rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))
  have readT := gh_sliding_codes_read Z td' ⟨⟨w',(iso.member w D w' D' wmap Dmap).mp wd⟩⟩ rd'
      ⟨w',(iso.member w D w' D' wmap Dmap).mp wd⟩
      ⟨α',(iso.member α D α' D' αmap Dmap).mp αd⟩
      ⟨z',(iso.member z D z' D' zmap Dmap).mp zd⟩
      ⟨t',(iso.member t D t' D' tmap Dmap).mp td0⟩
      ⟨p',(iso.member p D p' D' pmap Dmap).mp pd⟩
      ⟨q',(iso.member q D q' D' qmap Dmap).mp qd⟩
      ⟨a',(iso.member a D a' D' amap Dmap).mp ad⟩
      ⟨s',(iso.member s D s' D' smap Dmap).mp sd⟩ ηM rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))
  obtain ⟨pt',pq',syn',seq'⟩ := readT.mp (carry.mp (readU.mpr ⟨pt,pq,syn,seq⟩))
  have dt := tt D' (iso.function.bound_l Dmap).2
  exact ⟨gh_pair_cert_up Z dt pt',gh_pair_cert_up Z dt pq',gh_syntax_tape_up Z dt syn',
    gh_seq_tape_up Z dt seq'⟩

#print axioms gh_sliding_codes_collapse
end UltimateL.Intro.RankMarker
