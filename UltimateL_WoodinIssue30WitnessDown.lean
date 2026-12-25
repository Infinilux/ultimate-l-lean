import UltimateL_WoodinIssue30SeekStream
/-!
# Issue 30: descend a marked chart with a countably presented cut

An actual upper chart supplies both optional tests: a fixed partial
digit prescription and an old relation presenting the desired
predecessor order. No descent of the entire upper chart is assumed.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


structure Issue30Result (h a b T z g R F U V n : M.Domain) : Prop where
  graph : ∀ i, M.mem i n → ∀ j, Entry_d M i j g → Entry_d M i j h
  digits : ∃ y, Entry_d M a y F ∧
    ∀ i, M.mem i n → ∀ j k, Entry_d M i j y → Entry_d M i k z → j = k
  align : M.mem b n → Issue30Align (M:=M) n a b R T U V

theorem issue30_read_seek {w h a b T z n t s u v g A R F r U V : M.Domain}
    (frame : Issue30Frame Z w A R F) (node : Issue30Node Z g A R F r n t)
    (cu : Structure.IsRestrictionOf I u U n) (cv : Structure.IsRestrictionOf I v V n)
    (seek : Issue30Seek (M:=M) h a b T z n t s u v) :
    Issue30Result (M:=M) h a b T z g R F U V n := by
  obtain ⟨an,_,_,_,x,p,J,W,B,y,pack,_,xh,_,ay,bits,ok⟩ := seek
  obtain ⟨c,d,e,x',p',J',W',B',k₁,k₂,k₃,k₄,xg,_,ja,_,wr,_,_,lift⟩ := node
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_inj pack
    (show Issue30Pack (M:=M) t x' p' J' W' B' from ⟨c,d,e,k₁,k₂,k₃,k₄⟩)
  obtain ⟨y',ay',yy⟩ := lift a y ay
  have same i (ni : M.mem i n) j (nj : M.mem j n) : Entry_d M i j W ↔ Entry_d M i j R :=
    (wr i j).trans ⟨fun h => h.2.2,fun ij => ⟨(ja i).mpr ⟨ni,(frame.2.2.1 i j ij).1⟩,
      (ja j).mpr ⟨nj,(frame.2.2.1 i j ij).2⟩,ij⟩⟩
  have up i (ni : M.mem i n) j : Entry_d M i j u ↔ Entry_d M i j U :=
    (cu.2 i j).trans ⟨And.right,fun hit => ⟨ni,hit⟩⟩
  have vp i (ni : M.mem i n) j : Entry_d M i j v ↔ Entry_d M i j V :=
    (cv.2 i j).trans ⟨And.right,fun hit => ⟨ni,hit⟩⟩
  refine ⟨fun i ni j ij => issue30_entry_sub xh ((xg.2 _ _).mpr ⟨ni,ij⟩),
    ⟨y',ay',fun i ni j k ij ik => bits i j k ((yy.2 _ _).mpr ⟨ni,ij⟩) ik⟩,?_⟩
  intro bn
  obtain ⟨inv,ord⟩ := ok bn
  constructor
  · intro i ni j nj
    exact (and_congr (same i ni a an) (up i ni j)).symm.trans
      ((inv i ni j nj).trans (and_congr Iff.rfl (vp j nj i)))
  · intro i ni j nj k nk l nl ia ij ka kl
    exact (same i ni k nk).symm.trans (ord i ni j nj k nk l nl
      ((same i ni a an).mpr ia) ((up i ni j).mpr ij)
      ((same k nk a an).mpr ka) ((up k nk l).mpr kl))

theorem issue30_read_limit {w S h a b T z g A R F U V : M.Domain}
    (hw : M.IsOmega w) (aw : M.mem a w)
    (fh : Structure.IsSetFunctionFromTo I h w w) (fg : Structure.IsSetFunctionFromTo I g w w)
    (chart : Issue30Chart Z S w g A R F)
    (fu : Structure.IsSetFunctionFromTo I U w w) (fv : Structure.IsSetFunctionFromTo I V w w)
    (rows : ∀ i, M.mem i w → ∃ n, M.mem n w ∧ M.mem i n ∧
      Issue30Result (M:=M) h a b T z g R F U V n) :
    Issue30Evidence Z w S h a b T z := by
  have sub i j (ij : Entry_d M i j g) : Entry_d M i j h := by
    obtain ⟨_,_,ni,row⟩ := rows i (fg.input_mem_of_pairMember ij)
    exact row.graph _ ni _ ij
  have eq : g = h := by
    apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 fg.1.1 fh.1.1
    intro i j
    refine ⟨sub i j,fun ij => ?_⟩
    obtain ⟨k,_,ik⟩ := fg.2.2 i (fh.input_mem_of_pairMember ij)
    obtain rfl := fh.1.2 i j k ij (sub _ _ ik)
    exact ik
  subst g
  obtain ⟨_,_,_,first⟩ := rows a aw
  obtain ⟨y,ay,_⟩ := first.digits
  refine ⟨⟨A,R,F,y,U,V,chart,ay,?_,fu,fv,?_⟩⟩
  · intro i j k ij ik
    have fy := chart.1.2.2.2.2.2.2.2.2 _ _ ay
    obtain ⟨_,_,ni,row⟩ := rows i (fy.input_mem_of_pairMember ij)
    obtain ⟨y',ay',bits⟩ := row.digits
    obtain rfl := chart.1.2.2.2.2.2.2.1.2 _ _ _ ay ay'
    exact bits i ni j k ij ik
  · intro bw
    have beyond (i) (iw : M.mem i w) : ∃ n, M.mem n w ∧ M.mem i n ∧
        Issue30Align (M:=M) n a b R T U V := by
      obtain ⟨k,kw,ib⟩ := issue30_nat_join Z hw iw bw
      obtain ⟨n,nw,nk,row⟩ := rows k kw
      obtain ⟨ni,nb⟩ := ib n nw nk
      exact ⟨n,nw,ni,row.align nb⟩
    constructor
    · intro i iw j jw
      obtain ⟨k,kw,ij⟩ := issue30_nat_join Z hw iw jw
      obtain ⟨n,nw,nk,row⟩ := beyond k kw
      obtain ⟨ni,nj⟩ := ij n nw nk
      exact row.1 i ni j nj
    · intro i iw j jw l lw r rw
      obtain ⟨k,kw,ij⟩ := issue30_nat_join Z hw iw jw
      obtain ⟨s,sw,lr⟩ := issue30_nat_join Z hw lw rw
      obtain ⟨m,mw,ks⟩ := issue30_nat_join Z hw kw sw
      obtain ⟨n,nw,nm,row⟩ := beyond m mw
      obtain ⟨nk,ns⟩ := ks n nw nm
      obtain ⟨ni,nj⟩ := ij n nw nk
      obtain ⟨nl,nr⟩ := lr n nw ns
      exact row.2 i ni j nj l nl r nr

theorem issue30_witness_down {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
    {w L S h a b T z : M.Domain} (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
    (dc : Dc_d I w) (typed : Issue30Typed Z w S) (closed : Issue30Closed (M:=M) w S)
    (fh : Structure.IsSetFunctionFromTo I h w w) (aw : M.mem a w)
    (upper : Issue30Evidence ZN (k.map w) (k.map S) (k.map h) (k.map a)
      (k.map b) (k.map T) (k.map z)) :
    Issue30Evidence Z w S h a b T z := by
  have kw := image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP ZN) hw
  have ks := image_fseq_l Z ZN k.map k.inj k.full hw kw space
  have fk := image_function_l (hEN:=ZN.1) (hPN:=KP.exists_pair (ZF.modelsKP ZN))
    k.map k.inj k.full fh
  apply Classical.byContradiction
  intro no
  apply issue30_evidence_avoids_denial ZN kw ks fk upper
  apply issue30_denied_image Z ZN k
  apply issue30_denied_of_no_stream Z dc
  intro X pool f fn step
  have path : Issue30SeekTrail Z w S L h a b T z X f := ⟨pool,fn,step⟩
  obtain ⟨g,A,R,F,r,U,V,fg,chart,fu,fv,cuts⟩ :=
    issue30_seek_stream Z hw space typed path closed
  apply no
  apply issue30_read_limit Z hw aw fh fg chart fu fv
  intro i iw
  obtain ⟨j,n,t,s,u,v,_,ni,row⟩ := issue30_seek_row_above Z hw path iw
  obtain ⟨nw,_,_,_,_,_,_,seek⟩ := issue30_seek_row_info Z path hw row
  obtain ⟨lt,cu,cv⟩ := cuts _ _ _ _ _ _ row
  exact ⟨n,nw,ni,issue30_read_seek Z chart.1 lt cu cv seek⟩

#print axioms issue30_read_seek
#print axioms issue30_read_limit
#print axioms issue30_witness_down
end UltimateL.Intro.WeakCollapse
