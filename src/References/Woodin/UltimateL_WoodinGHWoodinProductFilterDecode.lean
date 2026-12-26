import UltimateL_WoodinGHWoodinWideRecovery

/-! # A uniform ground decoding chart, without a fictitious sample

The native product need not itself be a local HOD indexed by a set of
reals σ. The decoding arguments use exactly its actual table of valid
Borel representatives, its finite-word condition table, and equality of
the tested filter with Borel evaluation at the exterior real. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure RecoveryData (w S B L C x G : M.Domain) : Prop where
  code : ∀ q d, Rd_entry_d q d L → GhWideCode Z w S d
  filter : GhWideFilter Z w S B L x G
  cylinders : Fn0_d S B C
  prefixRead : ∀ s q, Rd_entry_d s q C → (M.mem q G ↔ M.MemberSubset s x)

private theorem covered {w S x r : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w w S) (xf : M.IsSetFunctionFromTo J x w w) (rx : M.mem r x) :
    ∃ s, M.mem s S ∧ M.MemberSubset s x ∧ M.mem r s := by
  obtain ⟨a,b,kp⟩ := xf.1.1 r rx
  have ab : Rd_entry_d a b x := ⟨r,kp,rx⟩
  obtain ⟨n,su,nw⟩ := hw.1.2 a (xf.input_mem_of_pairMember ab)
  obtain ⟨s,fn,cut,_⟩ := ds_prefix_l J Z hw xf nw
  obtain ⟨t,pr,ts⟩ := (cut.2 a b).mpr ⟨su.predecessor_mem,ab⟩
  exact ⟨s,(space s).mpr ⟨n,nw,fn⟩,(ds_restrict_iff_l J fn xf.1).mp cut,J.unique pr kp ▸ ts⟩

theorem recover_iff {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
    (onto : ∀ a, M.IsOrdinal a → ∃ b, e.map b=a)
    {v A B L C : N.Domain} {x G : M.Domain} (hv : N.IsOmega v)
    (space : Fseq_space_d J (e.map v) (e.map v) (e.map A)) (fx : Fn0_d (e.map v) (e.map v) x)
    (data : RecoveryData Z (e.map v) (e.map A) (e.map B) (e.map L) (e.map C) x G) :
    (∃ y, e.map y=x) ↔ ∃ F, e.map F=G := by
  let K' := ZF.modelsKP W
  let I := kp_pair_l K'
  have hw := image_omega_kp_l e.map e.inj e.full W K hv
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K') Z.1
  have pull := @image_entry_pull_l N M K' Z.1 e.map e.inj e.full
  constructor
  · rintro ⟨r,rfl⟩
    have valid {q d : N.Domain} (rd : Rd_entry_d q d L) : GhWideCode W v A d :=
      (gh_wide_code_absolute Z W e hv hw onto).mpr (data.code _ _ ((ent _ _ _).mp rd))
    have test q : GhWideAt W v A L q r ↔ GhWideAt Z (e.map v) (e.map A) (e.map L) (e.map q) (e.map r) := by
      constructor
      · rintro ⟨d,qd,yes⟩
        exact ⟨e.map d,(ent q d L).mp qd,(gh_wide_read_absolute Z W e hv hw (valid qd)).mp yes⟩
      · rintro ⟨d,qd,yes⟩
        obtain ⟨q',c,rc,eq,rfl⟩ := pull qd
        exact ⟨c,e.inj eq ▸ rc,(gh_wide_read_absolute Z W e hv hw (valid rc)).mpr yes⟩
    obtainₛ F,read := ⟪q ∈ B | GhWideAt(v,A,L,q,r)⟫ using I
    refine ⟨F,Z.1.eq_of_same_members _ _ fun q => ?_⟩
    constructor
    · intro qF
      obtain ⟨b,bF,rfl⟩ := (e.full F q).mp qF
      obtain ⟨bb,yes⟩ := (read b).mp bF
      exact (data.filter _).mpr ⟨e.mem.mpr bb,(test b).mp yes⟩
    · intro qG
      obtain ⟨qb,yes⟩ := (data.filter q).mp qG
      obtain ⟨b,bb,rfl⟩ := (e.full B q).mp qb
      exact e.mem.mpr ((read b).mpr ⟨bb,(test b).mpr yes⟩)
  · rintro ⟨F,rfl⟩
    obtainₛ T,tab := ⟪s ∈ A | ∃ q ∈ F, rd_entry0_sat_l(s,q,C)⟫ using I
    obtainₛ r,ur := ⟪⋃T⟫
    have law s : N.mem s T ↔ N.mem s A ∧ M.MemberSubset (e.map s) x := by
      refine (tab s).trans (and_congr_right fun sa => ⟨?_,?_⟩)
      · rintro ⟨q,qf,sq⟩
        exact (data.prefixRead _ _ ((ent s q C).mp sq)).mp (e.mem.mpr qf)
      · intro sx
        obtain ⟨q,qb,sq⟩ := data.cylinders.2.1 (e.map s) (e.mem.mpr sa)
        obtain ⟨b,_,rfl⟩ := (e.full B q).mp qb
        exact ⟨b,e.mem.mp ((data.prefixRead _ _ sq).mpr sx),(ent s b C).mpr sq⟩
    refine ⟨r,Z.1.eq_of_same_members _ _ fun y => ⟨?_,?_⟩⟩
    · intro yr
      obtain ⟨n,nr,rfl⟩ := (e.full r y).mp yr
      obtain ⟨s,st,ns⟩ := (ur n).mp nr
      exact ((law s).mp st).2 _ (e.mem.mpr ns)
    · intro yx
      obtain ⟨s,sa,sx,ys⟩ := covered Z hw space (fn0_function_l K fx) yx
      obtain ⟨s',sA,rfl⟩ := (e.full A s).mp sa
      obtain ⟨n,ns,rfl⟩ := (e.full s' y).mp ys
      exact e.mem.mpr ((ur n).mpr ⟨s',(law s').mpr ⟨sA,sx⟩,ns⟩)

#print axioms recover_iff
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
