import UltimateL_CaptureComplete
import YesMetaZFC.Model.SetTheory.Internal.RelativizationCorrect

namespace UltimateL.CaptureModel

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}

open UltimateL.CoveringInternal
universe v
variable {N : Structure.{v}} {C : M.Models ZFC} {CN : N.Models ZFC}
    {k : Kind} {δ b θ E F V : M.Domain} {names : List M.Domain} {a : Parameters M}
local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)
local notation "Z₀" => ZFC.models_zf_l C
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))


variable {J : kpair_convention_l.Interpretation M}

/-- Relativization for an internally elementary substructure with the
membership-plus-diagonal predicate encoding. The guard cannot be
allowed to lie on the predicate diagonal: otherwise its self-edge would
misrepresent membership in the smaller carrier. -/
theorem trace_internal_of_guard {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (zf : M.Models ZF) (hw : M.IsOmega ω) (ex : InternalElem I ω A W X)
    (bx : M.mem B X) (ba : Sub M B A) (tr : Trace M X B T)
    (ne : ∃ x, M.mem x T) (vb : Sub M V B)
    (guard : ¬ M.mem B W) (agree : ∀ x, M.mem x B → (M.mem x V ↔ M.mem x W)) :
    InternalElem I ω B V T := by
  obtain ⟨c,R,d,S,h,sub,e⟩ := ex
  have tb : Sub M T B := fun x hx => ((tr x).mp hx).2
  have tx : Sub M T X := fun x hx => ((tr x).mp hx).1
  obtain ⟨x,hx⟩ := ne
  obtain ⟨u,L,l⟩ := spred_exists_l I zf ⟨x,tb x hx⟩ vb
  obtain ⟨v,U,ts⟩ := smdl_substructure_l I zf l.1 tb ⟨x,hx⟩
  have rel (x y) (xb : M.mem x B) (yb : M.mem y B) :
      M.PairMember I x y L ↔ M.PairMember I x y R := by
    rw [l.2.2, h.2.2, agree x xb]
    exact ⟨fun a => ⟨ba x xb,ba y yb,a.2.2⟩,fun a => ⟨xb,yb,a.2.2⟩⟩
  have read (x) (xa : M.mem x A) : M.PairMember I x B R ↔ M.mem x B := by
    refine (h.2.2 x B).trans ⟨?_,fun h' => ⟨xa,sub.subset B bx,.inl h'⟩⟩
    rintro ⟨_,_,h' | ⟨rfl,h'⟩⟩
    · exact h'
    · exact (guard h').elim
  obtain ⟨C', hc⟩ := scode_exists_l I zf hw
  letₛ EA := ⟪ω ⟶ A⟫ using I
  letₛ EB := ⟪ω ⟶ B⟫ using I
  letₛ EX := ⟪ω ⟶ X⟫ using I
  letₛ ET := ⟪ω ⟶ T⟫ using I
  have ctxA : Sr_context_d I ω B L A R B EB EA := ⟨ba,rel,read,hEB,hEA⟩
  have ctxX : Sr_context_d I ω T U X S B ET EX := by
    refine ⟨tx,fun x y xt yt => ?_, fun x xx => ?_, hET, hEX⟩
    · rw [ts.relation,sub.relation,rel x y (tb x xt) (tb y yt)]
      exact ⟨fun a => ⟨tx x xt,tx y yt,a.2.2⟩,fun a => ⟨xt,yt,a.2.2⟩⟩
    · rw [sub.relation,read x (sub.subset x xx),tr]
      exact ⟨fun a => ⟨xx,a.2.2⟩,fun a => ⟨xx,bx,a.2⟩⟩
  refine ⟨u,L,v,U,l,ts,(selem_decode_l I zf.1 ts hc).mpr ?_⟩
  intro a f ha hf
  obtain ⟨n,P,r',code,hP,hr⟩ := (hc a).mp ha
  obtain ⟨b',m',Q,D',hb,bound,state⟩ := sr_compile_l I zf hw hP
  obtain ⟨s,_,rs⟩ := state.map.2.2 r' hr
  obtain ⟨a',ha'⟩ := I.total Q s
  have q : Sformula_d I ω a' m' Q s := ⟨ha',state.program,state.map.output_mem_of_pairMember rs⟩
  obtain ⟨g,upd,fg⟩ := senv_update_exists_l I zf (hf.mono_target_l I tx) hb bx
  have ag : Senv_agree_d I b' f g := by
    intro i w hi
    have hn : i ≠ b' := fun he => KP.mem_irrefl_d (ZF.modelsKP zf) b' (he ▸ hi)
    exact ((upd.2 i w).trans ((or_iff_right fun h => hn h.1).trans
      ⟨And.right,fun h => ⟨hn,h⟩⟩)).symm
  have bg := (upd.2 b' B).mpr (Or.inl ⟨rfl,rfl⟩)
  have ra := state.correct_l I zf hP bound ctxA hr rs f g
    ((hEB f).mpr (hf.mono_target_l I tb)) ((hEA g).mpr (fg.mono_target_l I sub.subset)) bg ag
  have rx := state.correct_l I zf hP bound ctxX hr rs f g ((hET f).mpr hf) ((hEX g).mpr fg) bg ag
  have p : Sformula_d I ω a n P r' := ⟨code,hP,hr⟩
  have eq := (selem_decode_l I zf.1 sub hc).mp e a' g ((hc a').mpr ⟨m',Q,s,q⟩) fg
  exact (satisfies_decode_l I zf.1 ts.source p hEB).trans (ra.trans
    ((satisfies_decode_l I zf.1 sub.source q hEA).symm.trans (eq.trans
    ((satisfies_decode_l I zf.1 sub.target q hEX).trans (rx.symm.trans
    (satisfies_decode_l I zf.1 ts.target p hET).symm)))))


/-- On rank segments the relation codes agree literally below the low
rank. This uses the relation-on-carrier clause in each named poset. -/
theorem named_codes_restrict {P Q S : M.Domain}
    (zf : M.Models ZF) (data : a.RankData (kp_pair_l (ZF.modelsKP zf)))
    (up : a.Upper (kp_pair_l (ZF.modelsKP zf)) W P R)
    (lo : a.Lower (kp_pair_l (ZF.modelsKP zf)) V Q S) :
    (¬ M.mem a.low W) ∧ Sub M V a.low ∧
      ∀ x, M.mem x a.low → (M.mem x V ↔ M.mem x W) := by
  let I := kp_pair_l (ZF.modelsKP zf)
  have tr := v_transitive_l I lo.rank
  have ba := data.low_sub zf
  have rel (x y) (xb : M.mem x a.low) (yb : M.mem y a.low) :
      Rd_entry_d x y V ↔ Rd_entry_d x y W :=
    (lo.agrees x xb y yb).symm.trans (up.agrees x (ba x xb) y (ba y yb))
  have vb : Sub M V a.low := by
    intro p hp
    obtain ⟨x,y,pair⟩ := lo.coded.1 p hp
    obtain ⟨xb,yb⟩ := lo.coded.2 x y ⟨p,pair,hp⟩
    exact ZF.v_kpair_mem_l zf lo.limit lo.rank xb yb pair
  refine ⟨?_,vb,fun p pb => ?_⟩
  · intro h
    obtain ⟨x,y,pair⟩ := up.coded.1 a.low h
    obtain ⟨s,t,sg,pr,st⟩ : KPair_d M a.low x y := pair
    obtain ⟨o,empty,ho⟩ := lo.isOmega.1.1
    have ob := tr a.delta (data.lowInside a.delta (by simp [Parameters.lowNames])) o
      (data.regular.isCardinal.1.transitive a.omega data.above o ho)
    rcases (st o).mp ob with rfl | rfl
    · exact empty x ((sg x).mpr rfl)
    · exact empty x ((pr x).mpr (.inl rfl))
  · constructor
    · intro pv
      obtain ⟨x,y,pair⟩ := lo.coded.1 p pv
      obtain ⟨xb,yb⟩ := lo.coded.2 x y ⟨p,pair,pv⟩
      obtain ⟨q,pair',qw⟩ := (rel x y xb yb).mp ⟨p,pair,pv⟩
      exact I.unique pair' pair ▸ qw
    · intro pw
      obtain ⟨x,y,pair⟩ := up.coded.1 p pw
      have xy : M.mem x a.low ∧ M.mem y a.low := by
        obtain ⟨s,t,_,pr,st⟩ : KPair_d M p x y := pair
        have tb := tr p pb t ((st t).mpr (.inr rfl))
        exact ⟨tr t tb x ((pr x).mpr (.inl rfl)),tr t tb y ((pr y).mpr (.inr rfl))⟩
      obtain ⟨q,pair',qv⟩ := (rel x y xy.1 xy.2).mpr ⟨p,pair,pw⟩
      exact I.unique pair' pair ▸ qv

/-- Exact image membership in the *internal* low carrier. No conversion
from external elementarity back to internal codes occurs here. -/
theorem named_trace_mem {P Q S : M.Domain}
    (zf : M.Models ZF) (data : a.RankData (kp_pair_l (ZF.modelsKP zf)))
    (up : a.Upper (kp_pair_l (ZF.modelsKP zf)) W P R)
    (lo : a.Lower (kp_pair_l (ZF.modelsKP zf)) V Q S)
    (xp : M.mem X P) (tr : Trace M X a.low T) : M.mem T Q := by
  have hx : a.HighCond (kp_pair_l (ZF.modelsKP zf)) X := up.sound zf xp
  have ht := hx.project data zf tr
  obtain ⟨guard,vb,agree⟩ := named_codes_restrict zf data up lo
  exact (lo.carrier T).mpr ⟨trace_internal_of_guard _ zf up.isOmega ((up.carrier X).mp xp).1
    (hx.named_low data) (data.low_sub zf) tr ⟨a.kappa,ht.2.1 _ (by simp [Parameters.lowNames])⟩
    vb guard agree,ht.2⟩


open YesMetaZFC.Model.Forcing.Internal

theorem named_trace_order {P Q S U : M.Domain}
    (zf : M.Models ZF) (data : a.RankData (kp_pair_l (ZF.modelsKP zf)))
    (up : a.Upper (kp_pair_l (ZF.modelsKP zf)) W P R)
    (lo : a.Lower (kp_pair_l (ZF.modelsKP zf)) V Q S)
    (xy : Entry_d M X Y R) (tx : Trace M X a.low T) (ty : Trace M Y a.low U) :
    Entry_d M T U S := by
  obtain ⟨xp,yp,ext⟩ := (up.graph X Y).mp xy
  exact (lo.graph T U).mpr ⟨named_trace_mem zf data up lo xp tx,
    named_trace_mem zf data up lo yp ty,ext.restrict ty tx⟩

end UltimateL.CaptureModel
