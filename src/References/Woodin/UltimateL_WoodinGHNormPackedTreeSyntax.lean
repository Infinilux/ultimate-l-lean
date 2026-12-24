import UltimateL_WoodinGHNormPackedTreeRead

/-! Bind all names. The single existential set quantifier packs a
valid oracle together with a checked arithmetic diagram. Both signs
are correct for every such oracle. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

namespace PackedTree
attribute [local irreducible] ghTablePair gh_real_edge_t gh_rt_decode_m ghNormMainLaneAt ghNormPairAt
variable {w R I x f g D Good X C F W T ζ : M.Domain}

def arg : Fin 4 → Fin 17 := ghNormOldIx 13
def named : Fin 13 → Fin 17 := ghNormNameIx 13
def at3 : Fin 3 → Fin 17 := arg ∘ Fin.succ
def arith : Fin 7 → Fin 17 := fun i => named (Fin.natAdd 6 i)

noncomputable def comp (ev : Rt_form_m 4) : Rt_form_m 17 :=
  strict ev at3 (named 0) (named 1) (named 2) (named 3)
    (ghNormSignedGood_t (arg 2) (arg 3) arith) (ghNormSignedAsk_t (arg 2) (arg 3) arith)

noncomputable def sign {k} (pos : Bool) (φ : Rt_form_m k) : Rt_form_m k :=
  if pos then φ else .neg φ

def side (pos : Bool) (P : Prop) : Prop := if pos then P else ¬P

noncomputable def body (pos : Bool) (valid : Rt_form_m 3) (ev : Rt_form_m 4) : Rt_form_m 17 :=
  let p := arg 2
  let q := arg 3
  .conj (ghNormThreeLanes_t p q)
    (.conj (ghNormFinalArithmetic_t p q arith)
      (.conj (ghNormPairAt (named 0) (named 1) p q (named 4))
        (.conj (ghNormPairAt (named 2) (named 3) p q (named 5))
          (.conj (ghNormPairAt (named 4) (named 5) p q (arg 0))
            (ghNormMainLaneAt (.conj (ghNormMainLaneAt valid at3 p q) (sign pos (comp ev))) id p q)))))

theorem sign_exact {k : Nat} {O : M.Domain} (pos : Bool) (φ : Rt_form_m k) (v : Fin k → M.Domain)
    {P : Prop} (eq : Rt_truth_d O R φ v ↔ P) :
    Rt_truth_d O R (sign pos φ) v ↔ side pos P := by
  cases pos
  · exact not_congr eq
  · exact eq

section
variable (real : Baire_d J w R) (idx : Kc_index_d J w f g) (words : Fseq_space_d J w w I)
    (ad : AD_d J) (dc : Dc_d J w)
    (valid : Rt_form_m 3) (ev : Rt_form_m 4)
    (allRead : ∀ H, GhNormCertValid R x f g valid H →
      ∀z, M.mem z D ↔ M.mem z R ∧ GhNormCertValue R x f g ev H z)
    (labels : ∀s, M.mem s Good ↔ ∃E, GhNormKeep Z w R I x f g D s E)
    (pack : GhNormPackedRank Z w R f g D Good ζ X C F W T)
    {H A Q O P : M.Domain} (v : Fin 17 → M.Domain)
    (vf : v (arg 2) = f) (vg : v (arg 3) = g) (vx : v (arg 1) = x) (vr : ∀i, M.mem (v i) R)
    (lanes : GhNormThreeLanes (M:=M) w R f g H A Q O P)
    (ha : Rt_truth_d P R (ghNormFinalArithmetic_t (arg 2) (arg 3) arith) v)
    (l : GhCodePair w f g (v (named 0)) (v (named 1)) (v (named 4)))
    (h : GhCodePair w f g (v (named 2)) (v (named 3)) (v (named 5)))
    (d : GhCodePair w f g (v (named 4)) (v (named 5)) (v (arg 0)))

include real idx words ad dc allRead labels pack vf vg vx vr lanes ha l h d in
theorem value (pos : Bool) :
    Rt_truth_d P R (ghNormMainLaneAt
      (.conj (ghNormMainLaneAt valid at3 (arg 2) (arg 3)) (sign pos (comp ev))) id (arg 2) (arg 3)) v
      ↔ GhNormCertValid R x f g valid H ∧ side pos (M.mem (v (arg 0)) T) := by
  obtain ⟨b,U,G,ar,names⟩ := gh_norm_final_arithmetic_sound Z real dc idx lanes
    (arg 2) (arg 3) arith v vf vg vr ha
  have bw := ar.omega
  subst w
  have ei : b.T = I := Z.1.eq_of_same_members _ _ (fun s => (ar.basis.finite s).trans (words s).symm)
  subst I
  have eo := gh_norm_three_lanes_ordinary Z lanes
  subst O
  have parser := gh_norm_concrete_cone_template Z ar real idx (arg 2) (arg 3) arith v vf vg vr names
  have vo : v ∘ at3 = fun i => [x,f,g].get i :=
    funext (Fin.cases vx (Fin.cases vf (Fin.cases vg (fun i => i.elim0))))
  have top := gh_norm_tagged_main_at Z real idx (fun z h => ((lanes.inner z).mp h).1)
    lanes.rankSubset lanes.outer
    (.conj (ghNormMainLaneAt valid at3 (arg 2) (arg 3)) (sign pos (comp ev))) id
    (arg 2) (arg 3) v vf vg vr
  have val := gh_norm_tagged_main_at Z real idx lanes.mainSubset lanes.arithSubset lanes.inner
    valid at3 (arg 2) (arg 3) v vf vg (fun _=>vr _)
  rw [vo] at val
  rw [show v ∘ id = v from rfl] at top
  rw [top]
  simp only [Rt_truth_d,val]
  have read (ok : GhNormCertValid R x f g valid H) :=
    sign_exact pos (comp ev) v (strict_exact Z ar.basis idx lanes.mainSubset lanes.arithSubset
      ev (allRead H ok) at3 v vf vg vx vr ad parser labels pack (named 0) (named 1)
      (named 2) (named 3) (named 4) (named 5) (arg 0) l h d)
  exact ⟨fun ⟨ok,bh⟩ => ⟨⟨lanes.mainSubset,ok⟩,(read ⟨lanes.mainSubset,ok⟩).mp bh⟩,
    fun ⟨ok,bh⟩ => ⟨ok.2,(read ok).mpr bh⟩⟩

include real idx vf vg vr in
theorem pair {Y : M.Domain} (i j k : Fin 17) :
    Rt_truth_d Y R (ghNormPairAt i j (arg 2) (arg 3) k) v ↔ GhCodePair w f g (v i) (v j) (v k) := by
  have jf : Kc_index_d J w (v (arg 2)) (v (arg 3)) := by rwa [vf,vg]
  have eq := gh_norm_pair_at_truth Z (O:=Y) real v i j _ _ k jf vr
  rw [vf,vg] at eq
  exact eq


include real idx words ad dc allRead labels pack in
theorem sigma (xr : M.mem x R) (existsH : ∃ H, GhNormCertValid R x f g valid H) (pos : Bool) :
    GhSigma21 (M:=M) R x f g (fun c => side pos (M.mem c T)) := by
  refine ⟨ghNormExistsBlock 13 (body pos valid ev),?_⟩
  intro c cr
  let args : Fin 4 → M.Domain := fun i => [c,x,f,g].get i
  have fre := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gre := (real.2 g).mpr (fn0_function_l K idx.snd)
  have rr : ∀i,M.mem (args i) R :=
    Fin.cases cr (Fin.cases xr (Fin.cases fre (Fin.cases gre (fun i=>i.elim0))))
  constructor
  · intro yes
    obtain ⟨H,ok⟩ := existsH
    obtain ⟨b,U,A,G,n,base,bs,bw,nr,names⟩ := gh_norm_arithmetic_named_helper_exists Z real idx
    obtain ⟨O,P,lanes⟩ := gh_norm_three_lanes_exists Z (w:=w) (f:=f) (g:=g) ok.1 base.1 ok.1
    have pr : M.MemberSubset P R := fun z h => ((lanes.outer z).mp h).1
    obtain ⟨u,u',uf,uf',d⟩ := gh_unpair_real Z idx (fn0_of_function_l K ((real.2 c).mp cr))
    obtain ⟨r,s,rf,sf,l⟩ := gh_unpair_real Z idx uf
    obtain ⟨r',s',rf',sf',h⟩ := gh_unpair_real Z idx uf'
    let names6 : Fin 6 → M.Domain := fun i => [r,s,r',s',u,u'].get i
    have six : ∀i,M.mem (names6 i) R :=
      Fin.cases ((real.2 r).mpr (fn0_function_l K rf))
        (Fin.cases ((real.2 s).mpr (fn0_function_l K sf))
          (Fin.cases ((real.2 r').mpr (fn0_function_l K rf'))
            (Fin.cases ((real.2 s').mpr (fn0_function_l K sf'))
              (Fin.cases ((real.2 u).mpr (fn0_function_l K uf))
                (Fin.cases ((real.2 u').mpr (fn0_function_l K uf')) (fun i=>i.elim0))))))
    let z : Fin 13 → M.Domain := fun i => Fin.addCases names6 n i
    have zr : ∀i,M.mem (z i) R := by
      intro i
      refine @Fin.addCases 6 7 (fun j => M.mem (z j) R) ?_ ?_ i
      · intro j
        simp only [z,Fin.addCases_left]
        exact six j
      · intro j
        simp only [z,Fin.addCases_right]
        exact nr j
    let t := ghNormBlockVals 13 z args
    have tr := gh_norm_block_real z args zr rr
    have tf : t (arg 2) = f := gh_norm_block_old z args 2
    have tg : t (arg 3) = g := gh_norm_block_old z args 3
    have tx : t (arg 1) = x := gh_norm_block_old z args 1
    have tn i : t (arith i) = n i := (gh_norm_block_name z args (Fin.natAdd 6 i)).trans
      (by simp only [z,Fin.addCases_right])
    have ar := (gh_norm_final_arithmetic_exact Z real dc idx lanes (arg 2) (arg 3) arith t tf tg tr).mpr
      ⟨b,U,G,base,bs,bw,fun i => by rw [tn]; exact names i⟩
    have first := (gh_norm_three_lanes_exact Z real idx pr (arg 2) (arg 3) t tf tg tr).mpr
      ⟨H,A,H,O,lanes⟩
    refine ⟨P,pr,(gh_norm_exists_block_exact (n:=13) P R _ args).mpr ⟨z,zr,first,ar,?_,?_,?_,?_⟩⟩
    · exact (pair Z real idx t tf tg tr (named 0) (named 1) (named 4)).mpr l
    · exact (pair Z real idx t tf tg tr (named 2) (named 3) (named 5)).mpr h
    · exact (pair Z real idx t tf tg tr (named 4) (named 5) (arg 0)).mpr d
    · exact (value Z real idx words ad dc valid ev allRead labels pack t tf tg tx tr lanes ar l h d pos).mpr
        ⟨ok,yes⟩
  · rintro ⟨P,pr,hit⟩
    obtain ⟨z,zr,first,ar,lu,hu,du,out⟩ := (gh_norm_exists_block_exact (n:=13) P R (body pos valid ev) args).mp hit
    let t := ghNormBlockVals 13 z args
    have tr := gh_norm_block_real z args zr rr
    have tf : t (arg 2) = f := gh_norm_block_old z args 2
    have tg : t (arg 3) = g := gh_norm_block_old z args 3
    have tx : t (arg 1) = x := gh_norm_block_old z args 1
    obtain ⟨H,A,Q,O,lanes⟩ := (gh_norm_three_lanes_exact Z real idx pr (arg 2) (arg 3) t tf tg tr).mp first
    have l := (pair Z real idx (Y:=P) t tf tg tr (named 0) (named 1) (named 4)).mp lu
    have h := (pair Z real idx (Y:=P) t tf tg tr (named 2) (named 3) (named 5)).mp hu
    have d := (pair Z real idx (Y:=P) t tf tg tr (named 4) (named 5) (arg 0)).mp du
    exact ((value Z real idx words ad dc valid ev allRead labels pack t tf tg tx tr lanes ar l h d pos).mp out).2

include real idx words ad dc allRead labels pack in
theorem delta (xr : M.mem x R) (existsH : ∃ H, GhNormCertValid R x f g valid H) :
    GhDelta21 R x f g T :=
  ⟨sigma Z real idx words ad dc valid ev allRead labels pack xr existsH true,
   sigma Z real idx words ad dc valid ev allRead labels pack xr existsH false⟩
end
end PackedTree
#print axioms PackedTree.delta
end UltimateL.Intro.RankMarker
