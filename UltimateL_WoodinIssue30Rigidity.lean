import UltimateL_WoodinIssue30NoClash

/-!
# Issue 30: rigidity at the old end of the finite test

On well-ordered comparable charts, any two-sided predecessor
matching must give the same marked label. This argument is internal;
it uses neither a preassigned ordinal nor external well-foundedness.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


theorem issue30_align_reverse {w a b R T U V : M.Domain}
    (h : Issue30Align (M:=M) w a b R T U V) :
    Issue30Align (M:=M) w b a T R V U := by
  refine ⟨fun i hi j hj => (h.1 j hj i hi).symm,?_⟩
  intro i hi j hj l hl r hr ib ij lb lr
  obtain ⟨ja,ji⟩ := (h.1 j hj i hi).mpr ⟨ib,ij⟩
  obtain ⟨ra,rl⟩ := (h.1 r hr l hl).mpr ⟨lb,lr⟩
  exact (h.2 j hj i hi r hr l hl ja ji ra rl).symm

private theorem same_pred {w B T D c d : M.Domain} (fr : Issue30Frame Z w B T D)
    (cb : M.mem c B) (db : M.mem d B)
    (equiv : ∀ t, M.mem t B → (Entry_d M t c T ↔ Entry_d M t d T)) : c = d := by
  obtain ⟨_,_,_,ir,tri,_⟩ := fr
  rcases tri c cb d db with eq | lt | gt
  · exact eq
  · exact (ir c cb ((equiv c cb).mpr lt)).elim
  · exact (ir d db ((equiv d db).mp gt)).elim

set_option maxHeartbeats 1900000 in
theorem issue30_alignment_rigid {w A R F B T D J U V a b z y : M.Domain}
    (fl : Issue30Frame Z w A R F) (fr : Issue30Frame Z w B T D)
    (wf : Wf_rel_d A R) (emb : Issue30Initial Z A R F B T D J)
    (fu : Structure.IsSetFunctionFromTo I U w w)
    (fv : Structure.IsSetFunctionFromTo I V w w)
    (ok : Issue30Align (M:=M) w a b R T U V)
    (lz : Entry_d M a z F) (ry : Entry_d M b y D) : z = y := by
  have full := fr
  obtain ⟨asm,_,rt,_,_,rtx,_,df,_⟩ := fl
  obtain ⟨bsm,_,tt,_,_,ttx,fd,dd,_⟩ := fr
  obtain ⟨fj,move⟩ := emb
  have aa := (df a).mpr ⟨z,lz⟩
  have bb := (dd b).mpr ⟨y,ry⟩
  have lmatch {i j} (ia : Entry_d M i a R) (ij : Entry_d M i j U) :
      Entry_d M j b T :=
    ((ok.1 i (fu.input_mem_of_pairMember ij) j (fu.output_mem_of_pairMember ij)).mp ⟨ia,ij⟩).1
  have rmatch {j} (jb : Entry_d M j b T) :
      ∃ i, M.mem i A ∧ Entry_d M i a R ∧ Entry_d M i j U := by
    have jw := bsm j (tt j b jb).1
    obtain ⟨i,iw,ji⟩ := fv.2.2 j jw
    obtain ⟨ia,ij⟩ := (ok.1 i iw j jw).mpr ⟨jb,ji⟩
    exact ⟨i,(rt i a ia).1,ia,ij⟩
  have ord {l r i j} (la : Entry_d M l a R) (lr : Entry_d M l r U)
      (ia : Entry_d M i a R) (ij : Entry_d M i j U) :
      Entry_d M l i R ↔ Entry_d M r j T :=
    ok.2 l (fu.input_mem_of_pairMember lr) r (fu.output_mem_of_pairMember lr)
      i (fu.input_mem_of_pairMember ij) j (fu.output_mem_of_pairMember ij) la lr ia ij
  obtainₛ E, bad := ⟪i ∈ A | entry_sat_l(i,a,R) ∧
    ∃ j, entry_sat_l(i,j,U) ∧ ¬ entry_sat_l(i,j,J)⟫
  have none i (ie : M.mem i E) : False := by
    obtain ⟨k,ke,least⟩ := wf E (fun s hs => ((bad s).mp hs).1) ⟨i,ie⟩
    obtain ⟨ka,lt,j,kj,fail⟩ := (bad k).mp ke
    obtain ⟨c,cb,kc⟩ := fj.2.2 k ka
    have jb := lmatch lt kj
    have ja := (tt j b jb).1
    have earlier {s r} (sa : M.mem s A) (sk : Entry_d M s k R)
        (sr : Entry_d M s r U) : Entry_d M s r J := by
      apply Classical.byContradiction
      intro error
      exact least s ((bad s).mpr ⟨sa,rtx s sa k ka a aa sk lt,r,sr,error⟩) sk
    have eq : c = j := by
      apply same_pred Z full cb ja
      intro t tb
      apply ((move k ka c cb kc).2 t tb).trans
      constructor
      · rintro ⟨s,sa,sk,st⟩
        obtain ⟨r,_,sr⟩ := fu.2.2 s (asm s sa)
        obtain rfl := fj.1.2 s t r st (earlier sa sk sr)
        exact (ord (rtx s sa k ka a aa sk lt) sr lt kj).mp sk
      · intro tj
        obtain ⟨s,sa,slt,st⟩ := rmatch (ttx t tb j ja b bb tj jb)
        have sk := (ord slt st lt kj).mpr tj
        exact ⟨s,sa,sk,earlier sa sk st⟩
    exact fail (eq ▸ kc)
  have agrees {i j} (ia : Entry_d M i a R) (ij : Entry_d M i j U) : Entry_d M i j J := by
    apply Classical.byContradiction
    exact fun fail => none i ((bad i).mpr ⟨(rt i a ia).1,ia,j,ij,fail⟩)
  obtain ⟨c,cb,ac⟩ := fj.2.2 a aa
  have eq : c = b := by
    apply same_pred Z full cb bb
    intro t tb
    apply ((move a aa c cb ac).2 t tb).trans
    constructor
    · rintro ⟨s,sa,sl,st⟩
      obtain ⟨r,_,sr⟩ := fu.2.2 s (asm s sa)
      obtain rfl := fj.1.2 s t r st (agrees sl sr)
      exact lmatch sl sr
    · intro tb'
      obtain ⟨s,sa,sl,st⟩ := rmatch tb'
      exact ⟨s,sa,sl,agrees sl st⟩
  exact fd.2 b z y ((move a aa b bb (eq ▸ ac)).1 z lz) ry

#print axioms issue30_alignment_rigid
end UltimateL.Intro.WeakCollapse
